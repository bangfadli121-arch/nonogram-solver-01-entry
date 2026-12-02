// Nonogram solver v1 — fresh implementation (written for this entry).
// Design: exact DP line solver (forward/backward feasibility) -> propagation to a
// fixed point -> full probing (each unknown cell tried both ways; a contradicting
// value is ruled out, cells both trials agree on are set) -> depth-first search
// branching on the first unknown cell of the most constrained line, probing at
// shallow depths. All budgets are counted in line solves (deterministic work),
// never wall-clock, so two executions write the same bytes.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

// Work budget: counted in line-solve calls. Shared across the whole set.
const TOTAL_LINE_BUDGET = 900000;
let workUsed = 0;

// ---------------------------------------------------------------- line solver
// Scratch buffers, allocated once per puzzle size, reused by every line solve.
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

// Solve one line exactly. `line` holds UNKNOWN/FILLED/EMPTY (length L), `clue` the
// block lengths. Writes the forced value (or UNKNOWN) per cell into `out`.
// Returns false on contradiction.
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

  // Boundary cells the recurrences read but never write (buffers are reused
  // across calls, so stale values would leak in): no blocks fit in zero cells,
  // and no blocks fit past the line's end.
  for (let j = 0; j <= k; j++) {
    fwd[j * S] = j === 0 ? 1 : 0;
    bwd[j * S + L] = j === k ? 1 : 0;
  }

  // fwd[j*S+i]: first j blocks fit inside cells [0, i).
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
  // bwd[j*S+i]: blocks j..k-1 fit inside cells [i, L).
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
  // Cells that may be empty: some split j with fwd[j][c] and bwd[j][c+1].
  const canEmpty = w.canEmpty;
  for (let c = 0; c < L; c++) {
    if (line[c] === FILLED) { canEmpty[c] = 0; continue; }
    let ce = 0;
    for (let j = 0; j <= k; j++) {
      if (fwd[j * S + c] === 1 && bwd[j * S + c + 1] === 1) { ce = 1; break; }
    }
    canEmpty[c] = ce;
  }
  // Cells that may be filled: covered by some legal placement of some block.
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

class Solver {
  constructor(p) {
    this.p = p;
    this.W = p.width;
    this.H = p.height;
    this.lw = new LineWork(Math.max(p.width, p.height));
    this.rowBuf = new Int8Array(p.width);
    this.rowOut = new Int8Array(p.width);
    this.colBuf = new Int8Array(p.height);
    this.colOut = new Int8Array(p.height);
    this.budget = 0; // per-puzzle line-solve budget (set by caller)
  }

  // Propagate to a fixed point. `grid` mutated. `dr`/`dc` dirty flags or null (=all).
  // Returns 'solved' | 'stuck' | 'contradiction' | 'budget'.
  propagate(grid, dr, dc) {
    const { W, H, p } = this;
    const rowDirty = dr || new Uint8Array(H).fill(1);
    const colDirty = dc || new Uint8Array(W).fill(1);
    for (let more = true; more;) {
      more = false;
      for (let y = 0; y < H; y++) {
        if (!rowDirty[y]) continue;
        rowDirty[y] = 0;
        let unk = 0;
        for (let x = 0; x < W; x++) {
          this.rowBuf[x] = grid[y * W + x];
          if (this.rowBuf[x] === UNKNOWN) unk++;
        }
        if (unk === 0) continue;
        if (workUsed >= this.budget) return 'budget';
        if (!solveLine(this.rowBuf, p.rows[y], this.rowOut, W, this.lw)) return 'contradiction';
        for (let x = 0; x < W; x++) {
          if (this.rowOut[x] !== this.rowBuf[x]) {
            grid[y * W + x] = this.rowOut[x];
            colDirty[x] = 1;
            more = true;
          }
        }
      }
      for (let x = 0; x < W; x++) {
        if (!colDirty[x]) continue;
        colDirty[x] = 0;
        let unk = 0;
        for (let y = 0; y < H; y++) {
          this.colBuf[y] = grid[y * W + x];
          if (this.colBuf[y] === UNKNOWN) unk++;
        }
        if (unk === 0) continue;
        if (workUsed >= this.budget) return 'budget';
        if (!solveLine(this.colBuf, p.cols[x], this.colOut, H, this.lw)) return 'contradiction';
        for (let y = 0; y < H; y++) {
          if (this.colOut[y] !== this.colBuf[y]) {
            grid[y * W + x] = this.colOut[y];
            rowDirty[y] = 1;
            more = true;
          }
        }
      }
    }
    for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) return 'stuck';
    return 'solved';
  }

  // Trial: copy grid, set one cell, propagate from its row/col only.
  trial(grid, cell, value) {
    const g = grid.slice();
    g[cell] = value;
    const dr = new Uint8Array(this.H);
    const dc = new Uint8Array(this.W);
    dr[(cell / this.W) | 0] = 1;
    dc[cell % this.W] = 1;
    const st = this.propagate(g, dr, dc);
    return { grid: g, status: st };
  }

  // Probing pass loop on `grid` (mutated). Returns status.
  probe(grid) {
    let st = this.propagate(grid, null, null);
    if (st !== 'stuck') return st;
    const { W, H } = this;
    const n = W * H;
    for (let moved = true; moved;) {
      moved = false;
      for (let cell = 0; cell < n; cell++) {
        if (grid[cell] !== UNKNOWN) continue;
        if (workUsed >= this.budget) return 'budget';
        const a = this.trial(grid, cell, FILLED);
        if (a.status === 'solved') { grid.set(a.grid); return 'solved'; }
        const b = this.trial(grid, cell, EMPTY);
        if (a.status === 'contradiction' && b.status === 'contradiction') return 'contradiction';
        if (b.status === 'solved' && a.status === 'contradiction') { grid.set(b.grid); return 'solved'; }
        if (a.status === 'contradiction') {
          grid[cell] = EMPTY;
          st = this.propagateFrom(grid, cell);
          if (st !== 'stuck') return st;
          moved = true;
        } else if (b.status === 'contradiction') {
          grid[cell] = FILLED;
          st = this.propagateFrom(grid, cell);
          if (st !== 'stuck') return st;
          moved = true;
        } else {
          let changed = false;
          for (let i = 0; i < n; i++) {
            if (grid[i] === UNKNOWN && a.grid[i] !== UNKNOWN && a.grid[i] === b.grid[i]) {
              grid[i] = a.grid[i];
              changed = true;
            }
          }
          if (changed) {
            moved = true;
            st = this.propagate(grid, null, null);
            if (st !== 'stuck') return st;
          }
        }
      }
    }
    return 'stuck';
  }

  // First unknown cell of the row/column with the fewest unknowns.
  branchCell(grid) {
    const { W, H } = this;
    let best = -1;
    let bestN = Infinity;
    for (let y = 0; y < H; y++) {
      let n = 0;
      let first = -1;
      for (let x = 0; x < W; x++) {
        if (grid[y * W + x] === UNKNOWN) { n++; if (first < 0) first = y * W + x; }
      }
      if (n > 0 && n < bestN) { bestN = n; best = first; }
    }
    for (let x = 0; x < W; x++) {
      let n = 0;
      let first = -1;
      for (let y = 0; y < H; y++) {
        if (grid[y * W + x] === UNKNOWN) { n++; if (first < 0) first = y * W + x; }
      }
      if (n > 0 && n < bestN) { bestN = n; best = first; }
    }
    return best;
  }

  dfs(grid, depth) {
    if (workUsed >= this.budget) return null;
    const st = depth <= 1 ? this.probe(grid) : this.propagate(grid, null, null);
    if (st === 'solved') return grid;
    if (st !== 'stuck') return null;
    const cell = this.branchCell(grid);
    if (cell < 0) return null;
    for (const v of [FILLED, EMPTY]) {
      const g = grid.slice();
      g[cell] = v;
      const r = this.dfs(g, depth + 1);
      if (r) return r;
      if (workUsed >= this.budget) return null;
    }
    return null;
  }

  solve() {
    const grid = new Int8Array(this.W * this.H);
    const r = this.dfs(grid, 0);
    return { grid: r || grid, solved: !!r };
  }
}

// propagate() above accepts (grid, dr, dc); the probe() single-cell-set path needs
// both dirty sets, so route through this small adapter.
Solver.prototype.propagateFrom = function (grid, cell) {
  const dr = new Uint8Array(this.H);
  const dc = new Uint8Array(this.W);
  dr[(cell / this.W) | 0] = 1;
  dc[cell % this.W] = 1;
  return this.propagate(grid, dr, dc);
};

// ---------------------------------------------------------------------- main
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const ids = readdirSync(I).sort();
const perPuzzle = Math.floor(TOTAL_LINE_BUDGET / Math.max(1, ids.length));
for (const id of ids) {
  const p = parsePuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
  const s = new Solver(p);
  const startWork = workUsed;
  s.budget = startWork + perPuzzle;
  const { grid } = s.solve();
  const lines = [];
  for (let y = 0; y < p.height; y++) {
    let row = '';
    for (let x = 0; x < p.width; x++) row += grid[y * p.width + x] === FILLED ? '#' : '.';
    lines.push(row);
  }
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), lines.join('\n') + '\n');
}
