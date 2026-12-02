// Nonogram solver v23 — v2 loopy-BP batch decimation + column-pair rescue.
// Port of exp/v23-colpair-rescue.mjs to standalone TypeScript (stdlib Node
// only, no kit import, no Date.now). Per puzzle: BP batch until solved /
// contradiction; on contradiction, ddmin the core (kit lineSolve oracle),
// unassign one/two top core columns from the ROUND-1 grid, then lineSolve
// -> probe -> small search per pair, under a deterministic global rescue
// work cap of 120.000 line solves. kitLineSolve validates a full grid at
// the end via verify() — the fix for the v2 false-solved bug (v18's
// Propagator skipped fully-assigned lines without re-validating them).
// All budgets are counted in work (line solves / BP iters), never
// wall-clock, so two executions write the same bytes. Unsolved puzzles
// still write a valid-format best-effort grid.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

// Deterministic work budgets (no wall clock anywhere).
const BP_EPS = 1e-6;
let workUsed = 0; // line solves (stats only; kitLineSolve counts locally)

// ---------------------------------------------------------------- line solver
class LineWork {
  constructor(maxLen) {
    this.maxLen = maxLen;
    this.maxK = Math.floor((maxLen + 1) / 2) + 1;
    const S = maxLen + 2;
    this.stride = S;
    this.fwd = new Uint8Array((this.maxK + 1) * S);
    this.bwd = new Uint8Array((this.maxK + 1) * S);
    this.emptyPref = new Int32Array(maxLen + 1);
    this.filledPref = new Int32Array(maxLen + 1);
    this.canEmpty = new Uint8Array(maxLen);
    this.fillDiff = new Int32Array(maxLen + 1);
  }
}

function solveLine(line, clue, out, L, w) {
  workUsed++;
  const k = clue.length;
  const S = w.stride;
  const fwd = w.fwd;
  const bwd = w.bwd;
  const eP = w.emptyPref;
  const fP = w.filledPref;
  eP[0] = 0;
  fP[0] = 0;
  for (let i = 0; i < L; i++) {
    eP[i + 1] = eP[i] + (line[i] === EMPTY ? 1 : 0);
    fP[i + 1] = fP[i] + (line[i] === FILLED ? 1 : 0);
  }
  const noEmpty = (a, b) => eP[b] - eP[a] === 0;
  const noFilled = (a, b) => fP[b] - fP[a] === 0;
  for (let j = 0; j <= k; j++) {
    fwd[j * S] = j === 0 ? 1 : 0;
    bwd[j * S + L] = j === k ? 1 : 0;
  }
  for (let i = 0; i <= L; i++) fwd[i] = noFilled(0, i) ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    const base = j * S;
    const prev = (j - 1) * S;
    for (let i = 1; i <= L; i++) {
      let ok = 0;
      if (fwd[base + i - 1] === 1 && line[i - 1] !== FILLED) ok = 1;
      else {
        const s = i - len;
        if (s >= 0 && noEmpty(s, i)) {
          if (j === 1) ok = fwd[s] === 1 ? 1 : 0;
          else if (s >= 1 && line[s - 1] !== FILLED && fwd[prev + s - 1] === 1) ok = 1;
        }
      }
      fwd[base + i] = ok;
    }
  }
  if (fwd[k * S + L] !== 1) return false;
  for (let i = 0; i <= L; i++) bwd[k * S + i] = noFilled(i, L) ? 1 : 0;
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j];
    const base = j * S;
    const next = (j + 1) * S;
    for (let i = L - 1; i >= 0; i--) {
      let ok = 0;
      if (line[i] !== FILLED && bwd[base + i + 1] === 1) ok = 1;
      else {
        const e = i + len;
        if (e <= L && noEmpty(i, e)) {
          if (j === k - 1) ok = bwd[k * S + e] === 1 ? 1 : 0;
          else if (e < L && line[e] !== FILLED && bwd[next + e + 1] === 1) ok = 1;
        }
      }
      bwd[base + i] = ok;
    }
  }
  const canEmpty = w.canEmpty;
  for (let c = 0; c < L; c++) {
    if (line[c] === FILLED) { canEmpty[c] = 0; continue; }
    let ce = 0;
    for (let j = 0; j <= k; j++) {
      if (fwd[j * S + c] === 1 && bwd[j * S + c + 1] === 1) { ce = 1; break; }
    }
    canEmpty[c] = ce;
  }
  const fd = w.fillDiff;
  for (let i = 0; i <= L; i++) fd[i] = 0;
  for (let j = 0; j < k; j++) {
    const len = clue[j];
    for (let s = 0; s + len <= L; s++) {
      if (!noEmpty(s, s + len)) continue;
      let left;
      if (j === 0) left = fwd[s] === 1;
      else left = s >= 1 && line[s - 1] !== FILLED && fwd[j * S + s - 1] === 1;
      if (!left) continue;
      const e = s + len;
      let right;
      if (j === k - 1) right = bwd[k * S + e] === 1;
      else right = e < L && line[e] !== FILLED && bwd[(j + 1) * S + e + 1] === 1;
      if (!right) continue;
      fd[s]++;
      fd[e]--;
    }
  }
  let run = 0;
  for (let c = 0; c < L; c++) {
    run += fd[c];
    const f = run > 0;
    const e = canEmpty[c] === 1;
    if (!f && !e) return false;
    out[c] = f && e ? UNKNOWN : f ? FILLED : EMPTY;
  }
  return true;
}

// ------------------------------------------------------------------- puzzle
function parsePuzzle(text) {
  const lines = text.trim().split('\n');
  const [width, height] = lines[0].split(' ').map(Number);
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(' ').map(Number));
  return {
    width,
    height,
    rows: lines.slice(1, 1 + height).map(clue),
    cols: lines.slice(1 + height, 1 + height + width).map(clue),
  };
}

// ------------------------------------------------------------------------ BP
// Loopy belief propagation. Factor graph: cells (binary) x row/col clue
// factors. msgR[c] = P(cell filled) from its row factor, msgC[c] from its
// column factor; var->row message = msgC (cavity), var->col = msgR.
// Line factor: weighted forward/backward DP over placements, exact
// factor->cell messages via sliding-window block products and prefix sums.
// Scratch buffers are allocated once and reused (no per-call allocation).
class BP {
  constructor(p) {
    this.p = p;
    this.W = p.width; this.H = p.height;
    const n = this.W * this.H;
    this.msgR = new Float64Array(n).fill(0.5);
    this.msgC = new Float64Array(n).fill(0.5);
    this.w1 = new Float64Array(Math.max(this.W, this.H));
    this.w0 = new Float64Array(Math.max(this.W, this.H));
    this.mu = new Float64Array(Math.max(this.W, this.H));
    let maxK = 0;
    for (const r of p.rows) if (r.length > maxK) maxK = r.length;
    for (const c of p.cols) if (c.length > maxK) maxK = c.length;
    const maxL = Math.max(this.W, this.H);
    const S = maxL + 1;
    this.scFwd = new Float64Array((maxK + 1) * S);
    this.scBwd = new Float64Array((maxK + 1) * S);
    this.scMu0 = new Float64Array(maxL);
    this.scMu1 = new Float64Array(maxL);
    this.scPrefQ = new Float64Array(maxL + 1);
  }
  lineFactor(w1, w0, clue, L, out) {
    const k = clue.length;
    const S = L + 1;
    const fwd = this.scFwd, bwd = this.scBwd;
    fwd[0] = 1;
    for (let i = 1; i <= L; i++) fwd[i] = fwd[i - 1] * w0[i - 1];
    for (let j = 1; j <= k; j++) {
      const len = clue[j - 1];
      const base = j * S, prev = (j - 1) * S;
      let prod = 1, zeros = 0;
      for (let u = 0; u < len; u++) { if (w1[u] === 0) zeros++; else prod *= w1[u]; }
      for (let i = 0; i <= L; i++) {
        let v = 0;
        if (i > 0) v += fwd[base + i - 1] * w0[i - 1];
        if (i >= len) {
          const s = i - len;
          const bp = zeros > 0 ? 0 : prod;
          if (bp !== 0) {
            if (j === 1) v += bp * fwd[s];
            else if (s >= 1) v += bp * fwd[prev + s - 1] * w0[s - 1];
          }
          if (i < L) {
            if (w1[s] === 0) zeros--; else prod /= w1[s];
            if (w1[i] === 0) zeros++; else prod *= w1[i];
          }
        }
        fwd[base + i] = v;
      }
    }
    bwd[k * S + L] = 1;
    for (let i = L - 1; i >= 0; i--) bwd[k * S + i] = bwd[k * S + i + 1] * w0[i];
    for (let j = k - 1; j >= 0; j--) {
      const len = clue[j];
      const base = j * S, next = (j + 1) * S;
      let prod = 1, zeros = 0;
      for (let u = L - len; u < L; u++) { if (w1[u] === 0) zeros++; else prod *= w1[u]; }
      for (let i = L; i >= 0; i--) {
        let v = 0;
        if (i < L) v += bwd[base + i + 1] * w0[i];
        if (i + len <= L) {
          const e = i + len;
          const bp = zeros > 0 ? 0 : prod;
          if (bp !== 0) {
            if (j === k - 1) v += bp * bwd[k * S + e];
            else if (e < L) v += bp * bwd[next + e + 1] * w0[e];
          }
          if (i > 0) {
            if (w1[e - 1] === 0) zeros--; else prod /= w1[e - 1];
            if (w1[i - 1] === 0) zeros++; else prod *= w1[i - 1];
          }
        }
        bwd[base + i] = v;
      }
    }
    let mxF = 0, mxB = 0;
    const tabLen = (k + 1) * S;
    for (let i = 0; i < tabLen; i++) if (fwd[i] > mxF) mxF = fwd[i];
    for (let i = 0; i < tabLen; i++) if (bwd[i] > mxB) mxB = bwd[i];
    if (mxF === 0 || mxB === 0) { out.fill(0.5); return; }
    const invF = 1 / mxF, invB = 1 / mxB;
    for (let i = 0; i < tabLen; i++) fwd[i] *= invF;
    for (let i = 0; i < tabLen; i++) bwd[i] *= invB;
    const mu0 = this.scMu0, mu1 = this.scMu1;
    for (let c = 0; c < L; c++) {
      let s = 0;
      for (let j = 0; j <= k; j++) s += fwd[j * S + c] * bwd[j * S + c + 1];
      mu0[c] = s;
    }
    mu1.fill(0, 0, L);
    const prefQ = this.scPrefQ;
    for (let j = 0; j < k; j++) {
      const len = clue[j];
      const nS = L - len + 1;
      if (nS <= 0) continue;
      let prod = 1, zeros = 0;
      for (let u = 0; u < len; u++) { if (w1[u] === 0) zeros++; else prod *= w1[u]; }
      prefQ[0] = 0;
      for (let s = 0; s < nS; s++) {
        const e = s + len;
        let left, right;
        if (j === 0) left = fwd[s];
        else left = s >= 1 ? fwd[j * S + s - 1] * w0[s - 1] : 0;
        if (j === k - 1) right = bwd[k * S + e];
        else right = e < L ? bwd[(j + 1) * S + e + 1] * w0[e] : 0;
        const bp = zeros > 0 ? 0 : prod;
        prefQ[s + 1] = prefQ[s] + left * bp * right;
        if (s + 1 < nS) {
          if (w1[s] === 0) zeros--; else prod /= w1[s];
          if (w1[e] === 0) zeros++; else prod *= w1[e];
        }
      }
      for (let c = 0; c < L; c++) {
        const lo = Math.max(0, c - len + 1);
        const hi = Math.min(c, nS - 1);
        if (hi >= lo) mu1[c] += prefQ[hi + 1] - prefQ[lo];
      }
    }
    for (let c = 0; c < L; c++) {
      const m1 = w1[c] > 0 ? mu1[c] / w1[c] : 0;
      const m0 = mu0[c];
      const tot = m0 + m1;
      out[c] = tot > 0 ? m1 / tot : 0.5;
    }
  }
  iterate(grid, lambda) {
    const { W, H, p } = this;
    let maxDelta = 0;
    for (let y = 0; y < H; y++) {
      const L = W;
      for (let x = 0; x < L; x++) {
        const c = y * W + x;
        if (grid[c] === FILLED) { this.w1[x] = 1; this.w0[x] = 0; }
        else if (grid[c] === EMPTY) { this.w1[x] = 0; this.w0[x] = 1; }
        else { const m = this.msgC[c]; this.w1[x] = Math.min(1 - BP_EPS, Math.max(BP_EPS, m)); this.w0[x] = 1 - this.w1[x]; }
      }
      this.lineFactor(this.w1, this.w0, p.rows[y], L, this.mu);
      for (let x = 0; x < L; x++) {
        const c = y * W + x;
        if (grid[c] !== UNKNOWN) continue;
        const nv = lambda * this.msgR[c] + (1 - lambda) * this.mu[x];
        const d = Math.abs(nv - this.msgR[c]);
        if (d > maxDelta) maxDelta = d;
        this.msgR[c] = nv;
      }
    }
    for (let x = 0; x < W; x++) {
      const L = H;
      for (let y = 0; y < L; y++) {
        const c = y * W + x;
        if (grid[c] === FILLED) { this.w1[y] = 1; this.w0[y] = 0; }
        else if (grid[c] === EMPTY) { this.w1[y] = 0; this.w0[y] = 1; }
        else { const m = this.msgR[c]; this.w1[y] = Math.min(1 - BP_EPS, Math.max(BP_EPS, m)); this.w0[y] = 1 - this.w1[y]; }
      }
      this.lineFactor(this.w1, this.w0, p.cols[x], L, this.mu);
      for (let y = 0; y < L; y++) {
        const c = y * W + x;
        if (grid[c] !== UNKNOWN) continue;
        const nv = lambda * this.msgC[c] + (1 - lambda) * this.mu[y];
        const d = Math.abs(nv - this.msgC[c]);
        if (d > maxDelta) maxDelta = d;
        this.msgC[c] = nv;
      }
    }
    return maxDelta;
  }
  run(grid, opts) {
    opts = opts || {};
    const lambda = opts.lambda === undefined ? 0.5 : opts.lambda;
    const tol = opts.tol === undefined ? 1e-4 : opts.tol;
    const maxIters = opts.maxIters === undefined ? 100 : opts.maxIters;
    let iters = 0, maxDelta = Infinity;
    for (; iters < maxIters; iters++) {
      maxDelta = this.iterate(grid, lambda);
      if (maxDelta < tol) break;
    }
    return { iters: iters + 1, maxDelta, contradiction: false };
  }
  beliefs(grid) {
    const n = this.W * this.H;
    const b = new Float64Array(n);
    for (let c = 0; c < n; c++) {
      if (grid[c] === FILLED) { b[c] = 1; continue; }
      if (grid[c] === EMPTY) { b[c] = 0; continue; }
      const r = this.msgR[c], cc = this.msgC[c];
      const num = r * cc, den = num + (1 - r) * (1 - cc);
      b[c] = den > 0 ? num / den : 0.5;
    }
    return b;
  }
}

// ---------------------------------------------------------------- kit ports
// Exact ports of kit nonogram.mjs lineSolve / probe / search / verify.
// Work-counted and deterministic (no wall clock anywhere). The kit's
// lineSolve validates a full grid at the end via verify() — that is the fix
// for the v2 false-solved bug: v18's Propagator skipped fully-assigned lines
// without re-validating them and could claim 'solved' for a grid that breaks
// a few clues (setB i007). This port follows the kit exactly, including
// work accounting (one line solve = one work unit, counted before the
// solve, 'stuck' when work exceeds budget).

function lineClue(cells) {
  const out = [];
  let run = 0;
  for (const c of cells) {
    if (c === FILLED) run++;
    else if (run > 0) { out.push(run); run = 0; }
  }
  if (run > 0) out.push(run);
  return out;
}

function kitVerify(p, grid) {
  const W = p.width, H = p.height;
  const same = (a, b) => a.length === b.length && a.every((v, i) => v === b[i]);
  for (let y = 0; y < H; y++) if (!same(lineClue(grid.subarray(y * W, (y + 1) * W)), p.rows[y])) return false;
  for (let x = 0; x < W; x++) {
    const col = new Array(H);
    for (let y = 0; y < H; y++) col[y] = grid[y * W + x];
    if (!same(lineClue(col), p.cols[x])) return false;
  }
  return true;
}

// Line solving to a fixed point on `grid` (changed in place), from the dirty
// lines given (all of them by default). {status: 'solved' | 'stuck' |
// 'contradiction', work}: work the line solves it spent; it stops at
// `budget` with status 'stuck'.
function kitLineSolve(p, grid, budget, dirtyRows, dirtyCols) {
  budget = budget === undefined ? Infinity : budget;
  const W = p.width, H = p.height;
  const rows = p.rows, cols = p.cols;
  const rowDirty = dirtyRows || new Uint8Array(H).fill(1);
  const colDirty = dirtyCols || new Uint8Array(W).fill(1);
  const lw = new LineWork(Math.max(W, H));
  const rowBuf = new Int8Array(W);
  const rowOut = new Int8Array(W);
  const colBuf = new Int8Array(H);
  const colOut = new Int8Array(H);
  let work = 0;
  for (let more = true; more;) {
    more = false;
    for (let y = 0; y < H; y++) {
      if (!rowDirty[y]) continue;
      rowDirty[y] = 0;
      let unknown = 0;
      for (let x = 0; x < W; x++) {
        rowBuf[x] = grid[y * W + x];
        if (rowBuf[x] === UNKNOWN) unknown++;
      }
      if (unknown === 0) continue;
      if (++work > budget) return { status: 'stuck', work };
      if (!solveLine(rowBuf, rows[y], rowOut, W, lw)) return { status: 'contradiction', work };
      for (let x = 0; x < W; x++) {
        if (rowOut[x] !== rowBuf[x]) {
          grid[y * W + x] = rowOut[x];
          colDirty[x] = 1;
          more = true;
        }
      }
    }
    for (let x = 0; x < W; x++) {
      if (!colDirty[x]) continue;
      colDirty[x] = 0;
      let unknown = 0;
      for (let y = 0; y < H; y++) {
        colBuf[y] = grid[y * W + x];
        if (colBuf[y] === UNKNOWN) unknown++;
      }
      if (unknown === 0) continue;
      if (++work > budget) return { status: 'stuck', work };
      if (!solveLine(colBuf, cols[x], colOut, H, lw)) return { status: 'contradiction', work };
      for (let y = 0; y < H; y++) {
        if (colOut[y] !== colBuf[y]) {
          grid[y * W + x] = colOut[y];
          rowDirty[y] = 1;
          more = true;
        }
      }
    }
  }
  // A grid with no unknown cell left is solved only if every line still
  // fits; a full line was skipped above.
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) return { status: 'stuck', work };
  return { status: kitVerify(p, grid) ? 'solved' : 'contradiction', work };
}

// Line solving with one cell set, on a copy: the copy and its status.
function trial(p, grid, cell, value, budget) {
  const g = grid.slice();
  g[cell] = value;
  const W = p.width, H = p.height;
  const dr = new Uint8Array(H);
  const dc = new Uint8Array(W);
  dr[(cell / W) | 0] = 1;
  dc[cell % W] = 1;
  const r = kitLineSolve(p, g, budget, dr, dc);
  return { grid: g, status: r.status, work: r.work };
}

// Probing on `grid` (changed in place): line solving, then each unknown cell
// tried filled and empty; a value that contradicts is ruled out (the other
// set), the cells both trials agree on are set, and it goes on until a full
// pass moves nothing. {status, work}.
function probe(p, grid, budget) {
  budget = budget === undefined ? Infinity : budget;
  let work = 0;
  let r = kitLineSolve(p, grid, budget);
  work += r.work;
  if (r.status !== 'stuck' || work > budget) return { status: r.status, work };
  for (let moved = true; moved;) {
    moved = false;
    for (let cell = 0; cell < grid.length; cell++) {
      if (grid[cell] !== UNKNOWN) continue;
      const a = trial(p, grid, cell, FILLED, budget - work);
      work += a.work;
      if (a.status === 'solved') {
        grid.set(a.grid);
        return { status: 'solved', work };
      }
      const b = trial(p, grid, cell, EMPTY, budget - work);
      work += b.work;
      if (work > budget) return { status: 'stuck', work };
      if (b.status === 'solved' && a.status === 'contradiction') {
        grid.set(b.grid);
        return { status: 'solved', work };
      }
      if (a.status === 'contradiction' && b.status === 'contradiction') return { status: 'contradiction', work };
      let changed = false;
      if (a.status === 'contradiction') {
        grid.set(b.grid);
        changed = true;
      } else if (b.status === 'contradiction') {
        grid.set(a.grid);
        changed = true;
      } else {
        for (let i = 0; i < grid.length; i++) {
          if (grid[i] === UNKNOWN && a.grid[i] !== UNKNOWN && a.grid[i] === b.grid[i]) {
            grid[i] = a.grid[i];
            changed = true;
          }
        }
        if (changed) {
          r = kitLineSolve(p, grid, budget - work);
          work += r.work;
          if (r.status !== 'stuck') return { status: r.status, work };
        }
      }
      if (changed) moved = true;
    }
  }
  return { status: 'stuck', work };
}

// The unknown cell to branch on: the first unknown cell of the line with
// the fewest unknown cells.
function branchCell(p, grid) {
  const W = p.width, H = p.height;
  let best = -1;
  let bestCount = Infinity;
  for (let y = 0; y < H; y++) {
    let n = 0;
    let first = -1;
    for (let x = 0; x < W; x++) if (grid[y * W + x] === UNKNOWN) {
      n++;
      if (first < 0) first = y * W + x;
    }
    if (n > 0 && n < bestCount) {
      bestCount = n;
      best = first;
    }
  }
  for (let x = 0; x < W; x++) {
    let n = 0;
    let first = -1;
    for (let y = 0; y < H; y++) if (grid[y * W + x] === UNKNOWN) {
      n++;
      if (first < 0) first = y * W + x;
    }
    if (n > 0 && n < bestCount) {
      bestCount = n;
      best = first;
    }
  }
  return best;
}

// Depth-first search for the puzzle's solutions: at most `limit` of them,
// within `budget` line solves. {solutions, work, complete}: complete when
// the whole tree was searched (or `limit` solutions found) within it.
function search(p, opts) {
  opts = opts || {};
  const limit = opts.limit === undefined ? 1 : opts.limit;
  const budget = opts.budget === undefined ? Infinity : opts.budget;
  const probing = !!opts.probing;
  const start = opts.start || null;
  const solutions = [];
  let work = 0;
  let out = false;
  const settle = (grid) => {
    const r = probing ? probe(p, grid, budget - work) : kitLineSolve(p, grid, budget - work);
    work += r.work;
    if (work > budget) out = true;
    return r.status;
  };
  const visit = (grid) => {
    if (out || solutions.length >= limit) return;
    const status = settle(grid);
    if (out || status === 'contradiction') return;
    if (status === 'solved') {
      solutions.push(grid);
      return;
    }
    const cell = branchCell(p, grid);
    for (const v of [FILLED, EMPTY]) {
      const g = grid.slice();
      g[cell] = v;
      visit(g);
      if (out || solutions.length >= limit) return;
    }
  };
  visit(start ? start.slice() : new Int8Array(p.width * p.height));
  return { solutions, work, complete: !out };
}

// ---------------------------------------------------------------------- v23
// v2 batch decimation (loopy BP + batch fix), exactly as the .mjs prototype:
// kit lineSolve to a fixed point each round, BP with lambda 0.3 / tol 1e-3
// (60 iters round 1, 30 after), adaptive threshold, single most-confident
// cell when a round fixes fewer than 10. round1Grid is the grid after the
// round-1 fix step.
function batchV2(p) {
  const W = p.width, H = p.height, n = W * H;
  const grid = new Int8Array(n);
  const bp = new BP(p);
  let thresh = 0.499, round = 0, round1Grid = null;
  while (true) {
    round++;
    const st = kitLineSolve(p, grid);
    if (st.status === 'solved') return { status: 'solved', grid, round, round1Grid };
    if (st.status === 'contradiction') return { status: 'contradiction', grid, round, round1Grid };
    bp.run(grid, { lambda: 0.3, tol: 1e-3, maxIters: round === 1 ? 60 : 30 });
    const b = bp.beliefs(grid);
    let fixed = 0;
    for (let c = 0; c < n; c++) { if (grid[c] !== UNKNOWN) continue; if (Math.abs(b[c] - 0.5) > thresh) { grid[c] = b[c] > 0.5 ? FILLED : EMPTY; fixed++; } }
    if (fixed < 20) thresh = Math.max(0.40, thresh - 0.02); else if (fixed >= 100) thresh = 0.499;
    if (fixed < 10) { let best = -1, bc = -1; for (let c = 0; c < n; c++) { if (grid[c] !== UNKNOWN) continue; const cf = Math.abs(b[c] - 0.5); if (cf > bc) { bc = cf; best = c; } } if (best >= 0) { grid[best] = b[best] > 0.5 ? FILLED : EMPTY; fixed++; } }
    if (round === 1) round1Grid = grid.slice();
    if (round > 200) return { status: 'roundcap', grid, round, round1Grid };
  }
}

// ddmin core (Zeller) over the contradiction grid, with the kit lineSolve
// contradiction test as the oracle. Returns the 1-minimal core cell list,
// its columns, and the oracle call count.
function ddminCoreCols(p, A) {
  const n = A.length, W = p.width;
  let calls = 0;
  function test(arr) {
    calls++;
    const g = new Int8Array(n);
    for (let i = 0; i < arr.length; i++) g[arr[i]] = A[arr[i]];
    return kitLineSolve(p, g).status === 'contradiction';
  }
  let S = [];
  for (let c = 0; c < n; c++) if (A[c] !== UNKNOWN) S.push(c);
  if (!test(S)) return { core: [], cols: [], calls };
  let nn = 2;
  while (S.length >= 2) {
    const chunk = Math.ceil(S.length / nn);
    let reduced = false;
    for (let i = 0; i < nn; i++) {
      const lo = i * chunk, hi = Math.min((i + 1) * chunk, S.length);
      if (lo >= hi) continue;
      const drop = new Set(S.slice(lo, hi));
      const rest = [];
      for (let j = 0; j < S.length; j++) if (!drop.has(S[j])) rest.push(S[j]);
      if (rest.length === 0) continue;
      if (test(rest)) { S = rest; nn = Math.max(nn - 1, 2); reduced = true; break; }
    }
    if (!reduced) { if (nn >= S.length) break; nn = Math.min(S.length, nn * 2); }
  }
  let changed = true;
  while (changed) {
    changed = false;
    for (let i = 0; i < S.length; i++) {
      const rest = S.slice(0, i).concat(S.slice(i + 1));
      if (test(rest)) { S = rest; changed = true; break; }
    }
  }
  const cols = [...new Set(S.map(c => c % W))].sort((a, b) => a - b);
  return { core: S, cols, calls };
}

// v23: v2 batch + column-pair rescue. Batch until contradiction, ddmin the
// core, unassign one/two top core columns from the ROUND-1 grid (not the
// contradiction grid), then lineSolve -> probe -> small search per pair.
// Deterministic global rescue work cap (120.000) bounds hopeless puzzles.
function solveV23(p, opts) {
  opts = opts || {};
  const W = p.width, H = p.height;
  const probeBudget = opts.probeBudget === undefined ? 20000 : opts.probeBudget;
  const searchBudget = opts.searchBudget === undefined ? 10000 : opts.searchBudget;
  const rescueWorkCap = opts.rescueWorkCap === undefined ? 120000 : opts.rescueWorkCap;
  const maxPairCols = opts.maxPairCols === undefined ? 12 : opts.maxPairCols;
  const stats = { batch: '', rescueTried: 0, rescueWork: 0, why: '' };
  const bc = batchV2(p);
  stats.batch = bc.status + ' r' + bc.round;
  if (bc.status === 'solved') { stats.why = 'batch-solved'; return { solved: true, grid: bc.grid, stats }; }
  if (bc.status !== 'contradiction') { stats.why = 'batch-' + bc.status; return { solved: false, bestGrid: bc.grid, stats }; }
  const dd = ddminCoreCols(p, bc.grid);
  const core = dd.core, cols = dd.cols;
  stats.coreSize = core.length; stats.coreCols = cols;
  const A1 = bc.round1Grid;
  const colCount = new Map();
  for (const c of core) colCount.set(c % W, (colCount.get(c % W) || 0) + 1);
  const ranked = cols.slice().sort((a, b) => (colCount.get(b) || 0) - (colCount.get(a) || 0));
  const topCols = ranked.slice(0, maxPairCols);
  stats.topCols = topCols;
  const colCells = new Map();
  for (const x of topCols) {
    const arr = [];
    for (let y = 0; y < H; y++) { const c = y * W + x; if (A1[c] !== UNKNOWN) arr.push(c); }
    colCells.set(x, arr);
  }
  const cands = [];
  for (const x of topCols) cands.push([x]);
  for (let i = 0; i < topCols.length; i++) for (let j = i + 1; j < topCols.length; j++) cands.push([topCols[i], topCols[j]]);
  let rescueWork = 0;
  for (const pair of cands) {
    if (rescueWork >= rescueWorkCap) { stats.why = 'rescue-work-cap'; stats.rescueWork = rescueWork; return { solved: false, bestGrid: bc.grid, stats }; }
    stats.rescueTried++;
    const g = A1.slice();
    for (const x of pair) for (const c of colCells.get(x)) g[c] = UNKNOWN;
    const ls = kitLineSolve(p, g);
    rescueWork += ls.work;
    if (ls.status === 'contradiction') continue;
    if (ls.status === 'solved') { stats.why = 'colpair ' + JSON.stringify(pair) + ' lineSolve-solved'; stats.rescueWork = rescueWork; return { solved: true, grid: g, stats }; }
    const pr = probe(p, g, probeBudget);
    rescueWork += pr.work;
    if (pr.status === 'contradiction') continue;
    if (pr.status === 'solved') { stats.why = 'colpair ' + JSON.stringify(pair) + ' probe-solved'; stats.rescueWork = rescueWork; return { solved: true, grid: g, stats }; }
    const sr = search(p, { limit: 1, budget: searchBudget, probing: false, start: g });
    rescueWork += sr.work;
    if (sr.solutions.length && kitVerify(p, sr.solutions[0])) {
      stats.why = 'colpair ' + JSON.stringify(pair) + ' search-solved work=' + sr.work;
      stats.rescueWork = rescueWork;
      return { solved: true, grid: sr.solutions[0], stats };
    }
  }
  stats.rescueWork = rescueWork;
  stats.why = 'no-pair-worked';
  return { solved: false, bestGrid: bc.grid, stats };
}

// ---------------------------------------------------------------------- main
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const ids = readdirSync(I).sort().filter(d => /^i\d+$/.test(d));
for (const id of ids) {
  const p = parsePuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
  const res = solveV23(p);
  let out = res.solved ? res.grid : res.bestGrid;
  if (!out) out = new Int8Array(p.width * p.height).fill(2);
  for (let c = 0; c < out.length; c++) if (out[c] === 0) out[c] = 2;
  const lines = [];
  for (let y = 0; y < p.height; y++) {
    let row = '';
    for (let x = 0; x < p.width; x++) row += out[y * p.width + x] === FILLED ? '#' : '.';
    lines.push(row);
  }
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), lines.join('\n') + '\n');
}
