// Nonogram solver: exact DP line solving + propagation + probing + placement-branching DFS.
//
// Deterministic by construction: no clock, no randomness, no environment-dependent
// branching. Work is budgeted by node counts only, never by wall time, so two runs
// write byte-identical output.
//
// A grid cell is -1 (unknown), 0 (empty) or 1 (filled).
import { mkdirSync, readdirSync, readFileSync, statSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// ---------------------------------------------------------------------------
// Scratch buffers, reused across calls (nothing allocated in the hot loops).
// ---------------------------------------------------------------------------
const MAXL = 256; // max line length + sentinel cell
const MAXB = 128; // max blocks per line
const SZ = (MAXL + 1) * (MAXB + 1);
const pref = new Uint8Array(SZ); // pref[i][j]: first j blocks fit in cells [0..i)
const prefG = new Uint8Array(SZ); // prefG[i][j]: first j blocks fit in [0..i), cell i-1 empty
const suffG = new Uint8Array(SZ); // suffG[i][j]: blocks j.. fit in [i..n'), cell i empty
const cntMemo = new Int32Array(SZ);
const ext = new Int8Array(MAXL + 1); // line cells + one forced-empty sentinel cell
const blk = new Int32Array(MAXL + 2); // prefix sums of "cell is known empty"
const diffA = new Int32Array(MAXL + 2);
const filledF = new Uint8Array(MAXL + 1);
const emptyF = new Uint8Array(MAXL + 1);
const lineBuf = new Int8Array(MAXL);
const forcedBuf = new Int8Array(MAXL);
// Propagate working arrays, reused across calls (propagate is never re-entered).
const MAXWH = 256; // max puzzle side the reused scratch buffers cover
const propRowUnk = new Int32Array(MAXWH);
const propColUnk = new Int32Array(MAXWH);
const propRowDirty = new Uint8Array(MAXWH);
const propColDirty = new Uint8Array(MAXWH);
const propQueue = new Int32Array(MAXWH * MAXWH + 2 * MAXWH + 16);
const tryGrid = new Int8Array(MAXWH * MAXWH); // scratch grid for probe trials

let curN = 0;
let curM = 0;
let curNp = 0;
let curW = 0;
let curCap = 0;
let curClue: number[] = [];

function loadLine(known: Int8Array, n: number, clue: number[]): void {
  curN = n;
  curM = clue.length;
  curNp = n + 1;
  curW = curM + 1;
  curClue = clue;
  for (let i = 0; i < n; i++) ext[i] = known[i];
  ext[n] = 0; // sentinel: a forced-empty cell past the end of the line
  blk[0] = 0;
  for (let i = 0; i < curNp; i++) blk[i + 1] = blk[i] + (ext[i] === 0 ? 1 : 0);
}

/** Cells [a, b) are all compatible with being filled (none is known empty). */
function windowFilled(a: number, b: number): boolean {
  return blk[b] - blk[a] === 0;
}

/**
 * Exact line solver. `known` holds -1/0/1 for a line of length n with the given
 * clue (block lengths). Writes forced values into `forced` (-1 = not forced).
 * Returns -1 when no completion of the line is consistent with `known`.
 */
function lineSolve(known: Int8Array, n: number, clue: number[], forced: Int8Array): number {
  if (n > MAXL - 1 || clue.length > MAXB) {
    // Outside the sized scratch tables: claim nothing forced (safe fallback).
    for (let p = 0; p < n; p++) forced[p] = -1;
    return 0;
  }
  loadLine(known, n, clue);
  const m = curM;
  const np = curNp;
  const W = curW;

  // pref[i][j]: first j blocks fit in cells [0..i).
  for (let j = 0; j <= m; j++) pref[j] = j === 0 ? 1 : 0;
  for (let i = 1; i <= np; i++) {
    const base = i * W;
    const prev = (i - 1) * W;
    const cellEmpty = ext[i - 1] !== 1;
    for (let j = 0; j <= m; j++) {
      let v = 0;
      if (cellEmpty && pref[prev + j]) v = 1;
      else if (j >= 1) {
        const L = clue[j - 1];
        if (i >= L && windowFilled(i - L, i)) {
          if (i - L === 0) {
            // Block starts at the very first cell: no gap cell before it.
            if (j - 1 === 0) v = 1;
          } else if (ext[i - L - 1] !== 1 && pref[(i - L - 1) * W + j - 1]) {
            v = 1;
          }
        }
      }
      pref[base + j] = v;
    }
  }
  if (!pref[np * W + m]) return -1; // no completion at all

  // prefG[i][j]: first j blocks fit in [0..i) with cell i-1 empty (a gap).
  for (let j = 0; j <= m; j++) prefG[j] = j === 0 ? 1 : 0;
  for (let i = 1; i <= np; i++) {
    const base = i * W;
    const prev = (i - 1) * W;
    const cellEmpty = ext[i - 1] !== 1;
    for (let j = 0; j <= m; j++) {
      let v = 0;
      if (cellEmpty && prefG[prev + j]) v = 1;
      else if (j >= 1) {
        const L = clue[j - 1];
        // Block occupies [i-1-L, i-1); cell i-1 is the gap after it.
        if (i - 1 >= L && windowFilled(i - 1 - L, i - 1) && cellEmpty && prefG[(i - 1 - L) * W + j - 1]) {
          v = 1;
        }
      }
      prefG[base + j] = v;
    }
  }

  // suffG[i][j]: blocks j.. fit in [i..np) with cell i empty (a gap).
  for (let j = 0; j <= m; j++) suffG[np * W + j] = j === m ? 1 : 0;
  for (let i = np - 1; i >= 0; i--) {
    const base = i * W;
    const next = (i + 1) * W;
    const cellEmpty = ext[i] !== 1;
    for (let j = 0; j <= m; j++) {
      let v = 0;
      if (cellEmpty && suffG[next + j]) v = 1;
      else if (j < m) {
        const L = clue[j];
        // Block j starts at i+1; cell i is the gap before it.
        if (i + 1 + L <= np && windowFilled(i + 1, i + 1 + L) && cellEmpty && suffG[(i + 1 + L) * W + j + 1]) {
          v = 1;
        }
      }
      suffG[base + j] = v;
    }
  }

  // A cell can be empty in some completion iff some split j works.
  for (let p = 0; p < n; p++) {
    let e = 0;
    for (let j = 0; j <= m; j++) {
      if (pref[p * W + j] && suffG[p * W + j]) {
        e = 1;
        break;
      }
    }
    emptyF[p] = e;
  }

  // A cell can be filled iff some block of some split covers it.
  for (let i = 0; i <= n; i++) diffA[i] = 0;
  for (let j = 0; j < m; j++) {
    const L = clue[j];
    for (let s = 0; s + L <= n; s++) {
      if (prefG[s * W + j] && windowFilled(s, s + L) && suffG[(s + L) * W + j + 1]) {
        diffA[s]++;
        diffA[s + L]--;
      }
    }
  }
  let run = 0;
  for (let p = 0; p < n; p++) {
    run += diffA[p];
    filledF[p] = run > 0 ? 1 : 0;
    if (filledF[p]) {
      forced[p] = emptyF[p] ? -1 : 1;
    } else if (emptyF[p]) {
      forced[p] = 0;
    } else {
      return -1; // neither value feasible: contradiction (unreachable when pref holds)
    }
  }
  return 0;
}

// ---------------------------------------------------------------------------
// Placement counting / enumeration (for branching).
// ---------------------------------------------------------------------------

/** Number of completions of blocks j.. in cells [i..np), capped at curCap+1. */
function ways(i: number, j: number): number {
  if (i === curNp) return j === curM ? 1 : 0;
  const idx = i * curW + j;
  const memo = cntMemo[idx];
  if (memo !== -1) return memo;
  let total = 0;
  if (ext[i] !== 1) total += ways(i + 1, j); // cell i empty
  if (j < curM) {
    const L = curClue[j];
    if (i + L <= curN && windowFilled(i, i + L) && ext[i + L] !== 1) {
      total += ways(i + L + 1, j + 1); // block j starts at i, gap at i+L
    }
  }
  if (total > curCap) total = curCap + 1;
  cntMemo[idx] = total;
  return total;
}

function resetMemo(): void {
  const lim = (curNp + 1) * curW;
  for (let k = 0; k < lim; k++) cntMemo[k] = -1;
}

function countPlacements(known: Int8Array, n: number, clue: number[], cap: number): number {
  loadLine(known, n, clue);
  curCap = cap;
  resetMemo();
  return ways(0, 0);
}

/** Enumerate up to `cap` completions of the line (deterministic order, block first). */
function enumPlacements(known: Int8Array, n: number, clue: number[], cap: number, out: Int8Array[]): void {
  loadLine(known, n, clue);
  curCap = cap;
  resetMemo();
  const line = new Int8Array(n);
  const dfsEnum = (i: number, j: number): void => {
    if (out.length >= cap) return;
    if (i === curNp) {
      if (j === curM) out.push(line.slice());
      return;
    }
    if (ways(i, j) === 0) return;
    if (j < curM) {
      const L = curClue[j];
      if (i + L <= curN && windowFilled(i, i + L) && ext[i + L] !== 1) {
        for (let k = i; k < i + L; k++) line[k] = 1;
        dfsEnum(i + L + 1, j + 1);
        for (let k = i; k < i + L; k++) line[k] = 0;
        if (out.length >= cap) return;
      }
    }
    if (ext[i] !== 1) {
      if (i < curN) line[i] = 0;
      dfsEnum(i + 1, j);
    }
  };
  dfsEnum(0, 0);
}

// ---------------------------------------------------------------------------
// Puzzle state and propagation.
// ---------------------------------------------------------------------------
type Puzzle = { w: number; h: number; rows: number[][]; cols: number[][] };
type SearchState = { nodes: number; budget: number; overBudget: boolean };

/**
 * Propagate exact line solving over rows/columns until a fixed point.
 * `dirtyRows`/`dirtyCols` name the lines that may need (re-)solving; null means
 * all lines (used at the root, where nothing is known solved yet). Callers must
 * guarantee every other line is already at a fixed point for the current grid.
 * Returns -1 on contradiction, else the number of cells still unknown.
 */
function propagate(grid: Int8Array, pz: Puzzle, dirtyRows: Uint8Array | null, dirtyCols: Uint8Array | null): number {
  const { w, h, rows, cols } = pz;
  const rowUnk = propRowUnk;
  const colUnk = propColUnk;
  for (let y = 0; y < h; y++) rowUnk[y] = 0;
  for (let x = 0; x < w; x++) colUnk[x] = 0;
  for (let y = 0; y < h; y++) {
    for (let x = 0; x < w; x++) {
      if (grid[y * w + x] === -1) {
        rowUnk[y]++;
        colUnk[x]++;
      }
    }
  }
  const rowDirty = propRowDirty;
  const colDirty = propColDirty;
  if (dirtyRows === null) {
    for (let y = 0; y < h; y++) rowDirty[y] = 1;
  } else {
    for (let y = 0; y < h; y++) rowDirty[y] = dirtyRows[y]!;
  }
  if (dirtyCols === null) {
    for (let x = 0; x < w; x++) colDirty[x] = 1;
  } else {
    for (let x = 0; x < w; x++) colDirty[x] = dirtyCols[x]!;
  }
  const queue = propQueue;
  let qh = 0;
  let qt = 0;
  for (let y = 0; y < h; y++) if (rowDirty[y]) queue[qt++] = y;
  for (let x = 0; x < w; x++) if (colDirty[x]) queue[qt++] = h + x;
  while (qh < qt) {
    const id = queue[qh++];
    if (id < h) {
      const y = id;
      rowDirty[y] = 0;
      if (rowUnk[y] === 0) continue;
      for (let x = 0; x < w; x++) lineBuf[x] = grid[y * w + x];
      if (lineSolve(lineBuf, w, rows[y], forcedBuf) === -1) return -1;
      for (let x = 0; x < w; x++) {
        const f = forcedBuf[x];
        if (f !== -1 && grid[y * w + x] === -1) {
          grid[y * w + x] = f;
          rowUnk[y]--;
          colUnk[x]--;
          if (!colDirty[x]) {
            colDirty[x] = 1;
            queue[qt++] = h + x;
          }
        }
      }
    } else {
      const x = id - h;
      colDirty[x] = 0;
      if (colUnk[x] === 0) continue;
      for (let y = 0; y < h; y++) lineBuf[y] = grid[y * w + x];
      if (lineSolve(lineBuf, h, cols[x], forcedBuf) === -1) return -1;
      for (let y = 0; y < h; y++) {
        const f = forcedBuf[y];
        if (f !== -1 && grid[y * w + x] === -1) {
          grid[y * w + x] = f;
          rowUnk[y]--;
          colUnk[x]--;
          if (!rowDirty[y]) {
            rowDirty[y] = 1;
            queue[qt++] = y;
          }
        }
      }
    }
  }
  let unk = 0;
  for (let y = 0; y < h; y++) unk += rowUnk[y];
  return unk;
}

type Branch =
  | { kind: 'place'; isRow: boolean; idx: number; placements: Int8Array[] }
  | { kind: 'cell'; x: number; y: number }
  | null;

const PLACE_CAP = 128; // branch over a line's placements only when few enough
const COUNT_CAP = 600;

/** Pick the branching move: the line with the fewest placements, else one cell. */
function chooseBranch(grid: Int8Array, pz: Puzzle): Branch {
  const { w, h, rows, cols } = pz;
  const rowUnk = new Int32Array(h);
  const colUnk = new Int32Array(w);
  for (let y = 0; y < h; y++) {
    for (let x = 0; x < w; x++) {
      if (grid[y * w + x] === -1) {
        rowUnk[y]++;
        colUnk[x]++;
      }
    }
  }
  type Cand = { isRow: boolean; idx: number; unk: number };
  const cands: Cand[] = [];
  for (let y = 0; y < h; y++) if (rowUnk[y] > 0) cands.push({ isRow: true, idx: y, unk: rowUnk[y] });
  for (let x = 0; x < w; x++) if (colUnk[x] > 0) cands.push({ isRow: false, idx: x, unk: colUnk[x] });
  if (cands.length === 0) return null;
  cands.sort((a, b) => a.unk - b.unk || (a.isRow === b.isRow ? a.idx - b.idx : a.isRow ? -1 : 1));
  const shortlist = cands.slice(0, 6);
  let best: Cand | null = null;
  let bestCount = COUNT_CAP + 1;
  for (const c of shortlist) {
    let cnt: number;
    if (c.isRow) {
      for (let x = 0; x < w; x++) lineBuf[x] = grid[c.idx * w + x];
      cnt = countPlacements(lineBuf, w, rows[c.idx], COUNT_CAP);
    } else {
      for (let y = 0; y < h; y++) lineBuf[y] = grid[y * w + c.idx];
      cnt = countPlacements(lineBuf, h, cols[c.idx], COUNT_CAP);
    }
    if (cnt === 0) return null; // contradiction (propagation should have caught it)
    if (cnt < bestCount) {
      bestCount = cnt;
      best = c;
      if (cnt === 1) break;
    }
  }
  if (best !== null && bestCount <= PLACE_CAP) {
    const placements: Int8Array[] = [];
    if (best.isRow) {
      for (let x = 0; x < w; x++) lineBuf[x] = grid[best.idx * w + x];
      enumPlacements(lineBuf, w, rows[best.idx], PLACE_CAP, placements);
    } else {
      for (let y = 0; y < h; y++) lineBuf[y] = grid[y * w + best.idx];
      enumPlacements(lineBuf, h, cols[best.idx], PLACE_CAP, placements);
    }
    if (placements.length > 0) return { kind: 'place', isRow: best.isRow, idx: best.idx, placements };
  }
  // Fall back to branching on the first unknown cell of the most-constrained line.
  const c = cands[0]!;
  if (c.isRow) {
    for (let x = 0; x < w; x++) if (grid[c.idx * w + x] === -1) return { kind: 'cell', x, y: c.idx };
  } else {
    for (let y = 0; y < h; y++) if (grid[y * w + c.idx] === -1) return { kind: 'cell', x: c.idx, y };
  }
  return null;
}

/**
 * Full probing (root only): try every unknown cell both ways with propagation;
 * a value that contradicts fixes the other value. Iterates to a fixed point:
 * each fixed cell can unlock further contradictions. Returns -1 on
 * contradiction, else the unknown count after a final propagation.
 */
function probe(grid: Int8Array, pz: Puzzle): number {
  const MAX_ROUNDS = 20;
  // Work budget (tries), never the clock: bounds the probe cost on the largest
  // puzzles while leaving the small/medium ones their full fixpoint.
  const TRY_CAP = 15000;
  let tries = 0;
  const dr = new Uint8Array(pz.h);
  const dc = new Uint8Array(pz.w);
  for (let round = 0; round < MAX_ROUNDS; round++) {
    let fixed = 0;
    for (let y = 0; y < pz.h; y++) {
      for (let x = 0; x < pz.w; x++) {
        const pos = y * pz.w + x;
        if (grid[pos] !== -1) continue;
        if (tries >= TRY_CAP) return propagate(grid, pz, null, null);
        dr.fill(0);
        dc.fill(0);
        dr[y] = 1;
        dc[x] = 1;
        tries++;
        tryGrid.set(grid);
        tryGrid[pos] = 0;
        const r0 = propagate(tryGrid, pz, dr, dc);
        if (r0 === -1) {
          grid[pos] = 1;
          const r = propagate(grid, pz, dr, dc);
          if (r === -1) return -1;
          fixed++;
          continue;
        }
        if (r0 === 0) {
          grid.set(tryGrid.subarray(0, grid.length));
          return 0;
        }
        if (tries >= TRY_CAP) return propagate(grid, pz, null, null);
        tries++;
        tryGrid.set(grid);
        tryGrid[pos] = 1;
        const r1 = propagate(tryGrid, pz, dr, dc);
        if (r1 === -1) {
          grid[pos] = 0;
          const r = propagate(grid, pz, dr, dc);
          if (r === -1) return -1;
          fixed++;
          continue;
        }
        if (r1 === 0) {
          grid.set(tryGrid.subarray(0, grid.length));
          return 0;
        }
      }
    }
    if (fixed === 0) break;
  }
  return propagate(grid, pz, null, null);
}

function applyPlacement(grid: Int8Array, pz: Puzzle, br: Extract<Branch, { kind: 'place' }>, pl: Int8Array): void {
  if (br.isRow) {
    for (let x = 0; x < pz.w; x++) grid[br.idx * pz.w + x] = pl[x]!;
  } else {
    for (let y = 0; y < pz.h; y++) grid[y * pz.w + br.idx] = pl[y]!;
  }
}

function dfs(
  grid: Int8Array,
  pz: Puzzle,
  depth: number,
  st: SearchState,
  dirtyRows: Uint8Array | null,
  dirtyCols: Uint8Array | null,
): boolean {
  st.nodes++;
  if (st.nodes > st.budget) {
    st.overBudget = true;
    return false;
  }
  let unk = propagate(grid, pz, dirtyRows, dirtyCols);
  if (unk === -1) return false;
  if (unk === 0) return true;
  if (depth === 0) {
    unk = probe(grid, pz);
    if (unk === -1) return false;
    if (unk === 0) return true;
  }
  const br = chooseBranch(grid, pz);
  if (br === null) return false;
  if (br.kind === 'place') {
    // Placing a whole row dirties every column (and vice versa); the placed
    // line itself is fully determined, so its own direction stays clean.
    const noRows = new Uint8Array(pz.h);
    const noCols = new Uint8Array(pz.w);
    for (const pl of br.placements) {
      const g2 = grid.slice();
      applyPlacement(g2, pz, br, pl);
      const ok = br.isRow
        ? dfs(g2, pz, depth + 1, st, noRows, null)
        : dfs(g2, pz, depth + 1, st, null, noCols);
      if (ok) {
        grid.set(g2);
        return true;
      }
      if (st.overBudget) return false;
    }
    return false;
  }
  const dr = new Uint8Array(pz.h);
  const dc = new Uint8Array(pz.w);
  dr[br.y] = 1;
  dc[br.x] = 1;
  for (const v of [1, 0]) {
    const g2 = grid.slice();
    g2[br.y * pz.w + br.x] = v;
    if (dfs(g2, pz, depth + 1, st, dr, dc)) {
      grid.set(g2);
      return true;
    }
    if (st.overBudget) return false;
  }
  return false;
}

function solvePuzzle(pz: Puzzle): { grid: Int8Array; solved: boolean; nodes: number } {
  const grid = new Int8Array(pz.w * pz.h).fill(-1);
  // Work budget (nodes), never the clock. The 60-70 tier does not solve even at
  // 30k nodes, so the cap keeps a futile search from eating the shared 60 s wall;
  // the small/medium tiers settle in a handful of nodes after probing.
  const st: SearchState = {
    nodes: 0,
    budget: Math.min(1200, 500 + Math.floor((pz.w * pz.h) / 4)),
    overBudget: false,
  };
  const solved = dfs(grid, pz, 0, st, null, null);
  return { grid, solved, nodes: st.nodes };
}

// ---------------------------------------------------------------------------
// Entry point: solve every instance in the input directory.
// ---------------------------------------------------------------------------
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

const clueOf = (line: string): number[] => {
  const t = line.trim();
  return t === '0' ? [] : t.split(/\s+/).map(Number);
};

for (const id of readdirSync(I).sort()) {
  const dir = join(I, id);
  let st;
  try {
    st = statSync(dir);
  } catch {
    continue;
  }
  if (!st.isDirectory()) continue;
  const text = readFileSync(join(dir, 'puzzle.txt'), 'utf8');
  const lines = text.trim().split('\n');
  const [w, h] = lines[0]!.trim().split(/\s+/).map(Number);
  const rows: number[][] = [];
  for (let y = 0; y < h!; y++) rows.push(clueOf(lines[1 + y]!));
  const cols: number[][] = [];
  for (let x = 0; x < w!; x++) cols.push(clueOf(lines[1 + h! + x]!));
  const pz: Puzzle = { w: w!, h: h!, rows, cols };
  const { grid } = solvePuzzle(pz);
  const outLines: string[] = [];
  for (let y = 0; y < h!; y++) {
    let s = '';
    for (let x = 0; x < w!; x++) s += grid[y * w! + x] === 1 ? '#' : '.';
    outLines.push(s);
  }
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), outLines.join('\n') + '\n');
}
