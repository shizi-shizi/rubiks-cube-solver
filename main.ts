// Rubik's Cube solver for make.fun's "Build the best Rubik's Cube solver, 29 November 2026".
// MIT License. My own implementation of Herbert Kociemba's two-phase algorithm:
// a cubie cube, Kociemba coordinates with pruning tables built at start-up, and an
// iterative-deepening search that spends a fixed node budget (never the clock, so two
// runs write identical bytes). On top of the plain search it also tries the cube under
// whole-cube rotations and its inverse, and shortens the result with window re-solves.
// It answers 10 scrambled cubes in one run, well inside the 60 s wall budget.
//
// Run: node main.ts  (reads MAKEFUN_INPUT_DIR, default /input; writes MAKEFUN_OUTPUT_DIR, default /output)
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

export const FACES = 'URFDLB';

// The 54 facelets, Kociemba order: faces U, R, F, D, L, B, nine facelets each, row by
// row as the face is seen from outside, U up for R, F, L, B, F at the bottom of U and
// at the top of D. A centre never moves, so facelet 9*i+4 always holds FACES[i].
const f = (face, n) => 9 * FACES.indexOf(face) + n - 1;
const CORNER_FACELET = [
  [f('U', 9), f('R', 1), f('F', 3)], [f('U', 7), f('F', 1), f('L', 3)],
  [f('U', 1), f('L', 1), f('B', 3)], [f('U', 3), f('B', 1), f('R', 3)],
  [f('D', 3), f('F', 9), f('R', 7)], [f('D', 1), f('L', 9), f('F', 7)],
  [f('D', 7), f('B', 9), f('L', 7)], [f('D', 9), f('R', 9), f('B', 7)],
];
const EDGE_FACELET = [
  [f('U', 6), f('R', 2)], [f('U', 8), f('F', 2)], [f('U', 4), f('L', 2)], [f('U', 2), f('B', 2)],
  [f('D', 6), f('R', 8)], [f('D', 2), f('F', 8)], [f('D', 4), f('L', 8)], [f('D', 8), f('B', 8)],
  [f('F', 6), f('R', 4)], [f('F', 4), f('L', 6)], [f('B', 6), f('L', 4)], [f('B', 4), f('R', 6)],
];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

// The six quarter turns, as cubie permutations. Corners are URF, UFL, ULB, UBR, DFR,
// DLF, DBL, DRB; edges UR, UF, UL, UB, DR, DF, DL, DB, FR, FL, BL, BR. For a turn,
// cp[i]/ep[i] is the cubie that moves into position i, co/eo its orientation change.
const BASIC = [
  { cp: [3, 0, 1, 2, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // U
  { cp: [4, 1, 2, 0, 7, 5, 6, 3], co: [2, 0, 0, 1, 1, 0, 0, 2], ep: [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // R
  { cp: [1, 5, 2, 3, 0, 4, 6, 7], co: [1, 2, 0, 0, 2, 1, 0, 0], ep: [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] }, // F
  { cp: [0, 1, 2, 3, 5, 6, 7, 4], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // D
  { cp: [0, 2, 6, 3, 4, 1, 5, 7], co: [0, 1, 2, 0, 0, 2, 1, 0], ep: [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // L
  { cp: [0, 1, 3, 7, 4, 5, 2, 6], co: [0, 0, 1, 2, 0, 0, 2, 1], ep: [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] }, // B
];

export const moveName = (m) => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];

export class Cube {
  constructor(o) {
    this.cp = o ? o.cp.slice() : [0, 1, 2, 3, 4, 5, 6, 7];
    this.co = o ? o.co.slice() : [0, 0, 0, 0, 0, 0, 0, 0];
    this.ep = o ? o.ep.slice() : [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11];
    this.eo = o ? o.eo.slice() : [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
  }
  clone() { return new Cube(this); }
  cornerMultiply(m) {
    const cp = new Array(8), co = new Array(8);
    for (let to = 0; to < 8; to++) { const from = m.cp[to]; cp[to] = this.cp[from]; co[to] = (this.co[from] + m.co[to]) % 3; }
    this.cp = cp; this.co = co; return this;
  }
  edgeMultiply(m) {
    const ep = new Array(12), eo = new Array(12);
    for (let to = 0; to < 12; to++) { const from = m.ep[to]; ep[to] = this.ep[from]; eo[to] = (this.eo[from] + m.eo[to]) % 2; }
    this.ep = ep; this.eo = eo; return this;
  }
  // Move number m = face*3 + power (0 quarter, 1 half, 2 counter-quarter).
  turn(m) {
    const face = BASIC[(m / 3) | 0];
    for (let k = 0; k <= m % 3; k++) this.cornerMultiply(face).edgeMultiply(face);
    return this;
  }
  apply(moves) { for (const m of moves) this.turn(m); return this; }
  isSolved() {
    for (let i = 0; i < 8; i++) if (this.cp[i] !== i || this.co[i] !== 0) return false;
    for (let i = 0; i < 12; i++) if (this.ep[i] !== i || this.eo[i] !== 0) return false;
    return true;
  }
  toFacelets() {
    const out = new Array(54);
    for (let i = 0; i < 6; i++) out[9 * i + 4] = FACES[i];
    for (let i = 0; i < 8; i++) for (let n = 0; n < 3; n++) out[CORNER_FACELET[i][(n + this.co[i]) % 3]] = CORNER_COLOR[this.cp[i]][n];
    for (let i = 0; i < 12; i++) for (let n = 0; n < 2; n++) out[EDGE_FACELET[i][(n + this.eo[i]) % 2]] = EDGE_COLOR[this.ep[i]][n];
    return out.join('');
  }
  static fromFacelets(s) {
    if (typeof s !== 'string' || !/^[URFDLB]{54}$/.test(s)) return null;
    for (let i = 0; i < 6; i++) if (s[9 * i + 4] !== FACES[i]) return null;
    const c = new Cube();
    const seenC = new Set();
    for (let i = 0; i < 8; i++) {
      let ori = 0;
      while (ori < 3 && s[CORNER_FACELET[i][ori]] !== 'U' && s[CORNER_FACELET[i][ori]] !== 'D') ori++;
      if (ori === 3) return null;
      const col1 = s[CORNER_FACELET[i][(ori + 1) % 3]];
      const col2 = s[CORNER_FACELET[i][(ori + 2) % 3]];
      const j = CORNER_COLOR.findIndex((cc) => cc[0] === s[CORNER_FACELET[i][ori]] && cc[1] === col1 && cc[2] === col2);
      if (j < 0 || seenC.has(j)) return null;
      seenC.add(j); c.cp[i] = j; c.co[i] = ori;
    }
    const seenE = new Set();
    for (let i = 0; i < 12; i++) {
      const a = s[EDGE_FACELET[i][0]], b = s[EDGE_FACELET[i][1]];
      let j = EDGE_COLOR.findIndex((ec) => ec[0] === a && ec[1] === b);
      let o = 0;
      if (j < 0) { j = EDGE_COLOR.findIndex((ec) => ec[0] === b && ec[1] === a); o = 1; }
      if (j < 0 || seenE.has(j)) return null;
      seenE.add(j); c.ep[i] = j; c.eo[i] = o;
    }
    if (c.toFacelets() !== s) return null;
    return c;
  }
  // The group inverse: a solution to the inverse, inverted, solves this cube.
  inverse() {
    const r = new Cube();
    for (let i = 0; i < 8; i++) { r.cp[this.cp[i]] = i; r.co[this.cp[i]] = (3 - this.co[i]) % 3; }
    for (let i = 0; i < 12; i++) { r.ep[this.ep[i]] = i; r.eo[this.ep[i]] = this.eo[i]; }
    return r;
  }
}

// ------------------------------------------------------------------ coordinates
// Kociemba coordinates: twist (corner orientation, 2187), flip (edge orientation,
// 2048), FRtoBR (the four middle-slice edges, 11880), URFtoDLF / URtoDF / URtoUL /
// UBtoDF (permutation indices of cubie subsets). A coordinate is a mixed-radix
// index: a combination part (which positions the subset occupies) times a
// permutation part (their order).

const factorial = (n) => { let r = 1; for (let i = 2; i <= n; i++) r *= i; return r; };
const cnk = (n, k) => {
  if (n < k) return 0;
  if (k > n / 2) k = n - k;
  let s = 1;
  for (let i = n, j = 1; i !== n - k; i--, j++) { s *= i; s /= j; }
  return s;
};
const rotL = (a, l, r) => { const t = a[l]; for (let i = l; i < r; i++) a[i] = a[i + 1]; a[r] = t; };
const rotR = (a, l, r) => { const t = a[r]; for (let i = r; i > l; i--) a[i] = a[i - 1]; a[l] = t; };

// Index of the permutation of cubies start..end among the corners (or edges).
function permIndex(corners, start, end, fromEnd = false) {
  const span = end - start, maxB = factorial(span + 1), last = corners ? 7 : 11, key = corners ? 'cp' : 'ep';
  const our = new Array(span + 1).fill(0);
  return {
    set(cube, index) {
      for (let i = 0; i <= span; i++) our[i] = i + start;
      let b = index % maxB, a = (index / maxB) | 0;
      const perm = cube[key];
      for (let i = 0; i <= last; i++) perm[i] = -1;
      for (let j = 1; j <= span; j++) {
        let k = b % (j + 1); b = (b / (j + 1)) | 0;
        while (k > 0) { rotR(our, 0, j); k--; }
      }
      let x = span;
      if (fromEnd) {
        for (let j = 0; j <= last; j++) {
          const c = cnk(last - j, x + 1);
          if (a - c >= 0) { perm[j] = our[span - x]; a -= c; x--; }
        }
      } else {
        for (let j = last; j >= 0; j--) {
          const c = cnk(j, x + 1);
          if (a - c >= 0) { perm[j] = our[x]; a -= c; x--; }
        }
      }
      return cube;
    },
    get(cube) {
      const perm = cube[key];
      for (let i = 0; i <= span; i++) our[i] = -1;
      let a = 0, b = 0, x = 0;
      if (fromEnd) {
        for (let j = last; j >= 0; j--) {
          if (start <= perm[j] && perm[j] <= end) { a += cnk(last - j, x + 1); our[span - x] = perm[j]; x++; }
        }
      } else {
        for (let j = 0; j <= last; j++) {
          if (start <= perm[j] && perm[j] <= end) { a += cnk(j, x + 1); our[x] = perm[j]; x++; }
        }
      }
      for (let j = span; j >= 0; j--) {
        let k = 0;
        while (our[j] !== start + j) { rotL(our, 0, j); k++; }
        b = (j + 1) * b + k;
      }
      return a * maxB + b;
    },
  };
}

const COORD = {
  twist: {
    set(cube, v) {
      let parity = 0;
      for (let i = 6; i >= 0; i--) { const o = v % 3; v = (v / 3) | 0; cube.co[i] = o; parity += o; }
      cube.co[7] = (3 - (parity % 3)) % 3; return cube;
    },
    get(cube) { let v = 0; for (let i = 0; i <= 6; i++) v = 3 * v + cube.co[i]; return v; },
  },
  flip: {
    set(cube, v) {
      let parity = 0;
      for (let i = 10; i >= 0; i--) { const o = v % 2; v = (v / 2) | 0; cube.eo[i] = o; parity += o; }
      cube.eo[11] = (2 - (parity % 2)) % 2; return cube;
    },
    get(cube) { let v = 0; for (let i = 0; i <= 10; i++) v = 2 * v + cube.eo[i]; return v; },
  },
  URFtoDLF: permIndex(true, 0, 5),
  URtoUL: permIndex(false, 0, 2),
  UBtoDF: permIndex(false, 3, 5),
  URtoDF: permIndex(false, 0, 5),
  FRtoBR: permIndex(false, 8, 11, true),
};

const cornerParity = (cube) => {
  let s = 0;
  for (let i = 7; i >= 1; i--) for (let j = i - 1; j >= 0; j--) if (cube.cp[j] > cube.cp[i]) s++;
  return s % 2;
};

// ------------------------------------------------------------------ tables
const N_TWIST = 2187, N_FLIP = 2048, N_FRtoBR = 11880, N_SLICE = 495, N_SLICE2 = 24;
const N_URFtoDLF = 20160, N_URtoDF = 20160, N_URtoUL = 1320, N_UBtoDF = 1320;
const PARITY_MOVE = [
  [1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1],
  [0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0],
];
// Phase 2 moves only: U, U2, U', R2, F2, D, D2, D', L2, B2.
const MOVES2 = [0, 1, 2, 4, 7, 9, 10, 11, 13, 16];
const IN_MOVES2 = new Uint8Array(18);
for (const m of MOVES2) IN_MOVES2[m] = 1;
// Moves allowed after a move of face f: no face twice running, opposite faces only
// in the order U D, R L, F B (face f and f-3 are opposites; 6 means "no last move").
const NEXT1 = Array.from({ length: 7 }, (_, last) => {
  const out = [];
  for (let face = 0; face < 6; face++) if (last === 6 || (face !== last && face !== last - 3)) for (let p = 0; p < 3; p++) out.push(face * 3 + p);
  return Int8Array.from(out);
});
const NEXT2 = Array.from({ length: 7 }, (_, last) => Int8Array.from(MOVES2.filter((m) => last === 6 || (((m / 3) | 0) !== last && ((m / 3) | 0) !== last - 3))));

const T = {};

function buildMoveTable(corners, coord, size) {
  const table = new Int32Array(size * 18);
  const cube = new Cube();
  const apply = corners ? 'cornerMultiply' : 'edgeMultiply';
  for (let i = 0; i < size; i++) {
    COORD[coord].set(cube, i);
    for (let j = 0; j < 6; j++) {
      for (let k = 0; k < 3; k++) { cube[apply](BASIC[j]); table[i * 18 + j * 3 + k] = COORD[coord].get(cube); }
      cube[apply](BASIC[j]);
    }
  }
  return table;
}

// Breadth-first distances from 0 under the given moves (queue BFS).
function buildPruningTable(size, moves, next) {
  const table = new Uint8Array(size).fill(255);
  const queue = new Int32Array(size);
  table[0] = 0; queue[0] = 0;
  let head = 0, tail = 1;
  while (head < tail) {
    const i = queue[head++], d = table[i];
    for (const m of moves) {
      const j = next(i, m);
      if (table[j] === 255) { table[j] = d + 1; queue[tail++] = j; }
    }
  }
  return table;
}

export function initTables() {
  if (T.ready) return;
  T.twist = buildMoveTable(true, 'twist', N_TWIST);
  T.flip = buildMoveTable(false, 'flip', N_FLIP);
  T.FRtoBR = buildMoveTable(false, 'FRtoBR', N_FRtoBR);
  T.URFtoDLF = buildMoveTable(true, 'URFtoDLF', N_URFtoDLF);
  T.URtoDF = buildMoveTable(false, 'URtoDF', N_URtoDF);
  T.URtoUL = buildMoveTable(false, 'URtoUL', N_URtoUL);
  T.UBtoDF = buildMoveTable(false, 'UBtoDF', N_UBtoDF);
  // Merge the two 6-edge halves (URtoUL, UBtoDF) into the 12-edge coordinate.
  T.merge = new Int32Array(336 * 336);
  const a = new Cube(), b = new Cube();
  for (let x = 0; x < 336; x++) for (let y = 0; y < 336; y++) {
    COORD.URtoUL.set(a, x); COORD.UBtoDF.set(b, y);
    let bad = false;
    for (let i = 0; i < 8; i++) {
      if (a.ep[i] !== -1) {
        if (b.ep[i] !== -1) { bad = true; break; }
        b.ep[i] = a.ep[i];
      }
    }
    T.merge[x * 336 + y] = bad ? -1 : COORD.URtoDF.get(b);
  }
  const all = Array.from({ length: 18 }, (_, m) => m);
  const sliceOf = (frtobr) => (frtobr / 24) | 0;
  T.sliceTwist = buildPruningTable(N_SLICE * N_TWIST, all, (i, m) => {
    const slice = i % N_SLICE, twist = (i / N_SLICE) | 0;
    return T.twist[twist * 18 + m] * N_SLICE + sliceOf(T.FRtoBR[slice * 24 * 18 + m]);
  });
  T.sliceFlip = buildPruningTable(N_SLICE * N_FLIP, all, (i, m) => {
    const slice = i % N_SLICE, flip = (i / N_SLICE) | 0;
    return T.flip[flip * 18 + m] * N_SLICE + sliceOf(T.FRtoBR[slice * 24 * 18 + m]);
  });
  T.sliceURFtoDLFParity = buildPruningTable(N_SLICE2 * N_URFtoDLF * 2, MOVES2, (i, m) => {
    const parity = i % 2, slice = ((i / 2) | 0) % N_SLICE2, c = (i / 2 / N_SLICE2) | 0;
    return (T.URFtoDLF[c * 18 + m] * N_SLICE2 + T.FRtoBR[slice * 18 + m]) * 2 + PARITY_MOVE[parity][m];
  });
  T.sliceURtoDFParity = buildPruningTable(N_SLICE2 * N_URtoDF * 2, MOVES2, (i, m) => {
    const parity = i % 2, slice = ((i / 2) | 0) % N_SLICE2, c = (i / 2 / N_SLICE2) | 0;
    return (T.URtoDF[c * 18 + m] * N_SLICE2 + T.FRtoBR[slice * 18 + m]) * 2 + PARITY_MOVE[parity][m];
  });
  T.ready = true;
}

// ------------------------------------------------------------------ the search
// Phase 1 by iterative deepening into the subgroup <U, D, R2, F2, L2, B2> (all
// corners and edges oriented, middle-slice edges in the slice), then phase 2
// inside the moves left. With `first` it stops at its first solution; otherwise
// it keeps searching for shorter ones until `nodes` are spent. The search counts
// nodes, never the clock, so it is deterministic. Returns {moves, nodes}.
export function solve(cube, { maxLength = 22, nodes = Infinity, first = false, shift = 0, rev = false } = {}) {
  initTables();
  const flip0 = COORD.flip.get(cube), twist0 = COORD.twist.get(cube);
  const frtobr0 = COORD.FRtoBR.get(cube), slice0 = (frtobr0 / 24) | 0;
  const parity0 = cornerParity(cube);
  const urftodlf0 = COORD.URFtoDLF.get(cube), urtoul0 = COORD.URtoUL.get(cube), ubtodf0 = COORD.UBtoDF.get(cube);

  const path = new Int8Array(64);
  let best = null, bestLen = maxLength + 1, spent = 0, stop = false;

  const dist1 = (flip, twist, slice) => Math.max(T.sliceFlip[N_SLICE * flip + slice], T.sliceTwist[N_SLICE * twist + slice]);
  const dist2 = (urtodf, urftodlf, frtobr, parity) =>
    Math.max(T.sliceURtoDFParity[(N_SLICE2 * urtodf + frtobr) * 2 + parity], T.sliceURFtoDLFParity[(N_SLICE2 * urftodlf + frtobr) * 2 + parity]);

  function phase2(depth, togo, urtodf, urftodlf, frtobr, parity, last) {
    if (++spent > nodes) { stop = true; return false; }
    if (togo === 0) return dist2(urtodf, urftodlf, frtobr, parity) === 0;
    if (dist2(urtodf, urftodlf, frtobr, parity) > togo) return false;
    const next = NEXT2[last];
    for (let kk = 0; kk < next.length; kk++) {
      const k = rev ? next.length - 1 - kk : kk;
      const m = next[(k + shift) % next.length];
      path[depth] = m;
      if (phase2(depth + 1, togo - 1, T.URtoDF[urtodf * 18 + m], T.URFtoDLF[urftodlf * 18 + m], T.FRtoBR[frtobr * 18 + m], PARITY_MOVE[parity][m], (m / 3) | 0)) return true;
      if (stop) return false;
    }
    return false;
  }

  function startPhase2(d1) {
    let urftodlf = urftodlf0, frtobr = frtobr0, parity = parity0, urtoul = urtoul0, ubtodf = ubtodf0;
    for (let i = 0; i < d1; i++) {
      const m = path[i];
      urftodlf = T.URFtoDLF[urftodlf * 18 + m]; frtobr = T.FRtoBR[frtobr * 18 + m];
      parity = PARITY_MOVE[parity][m]; urtoul = T.URtoUL[urtoul * 18 + m]; ubtodf = T.UBtoDF[ubtodf * 18 + m];
    }
    const urtodf = T.merge[urtoul * 336 + ubtodf];
    const last = d1 === 0 ? 6 : (path[d1 - 1] / 3) | 0;
    const d2min = dist2(urtodf, urftodlf, frtobr, parity);
    for (let d2 = d2min; d1 + d2 < bestLen; d2++) {
      if (phase2(d1, d2, urtodf, urftodlf, frtobr, parity, last)) {
        best = Array.from(path.subarray(0, d1 + d2)); bestLen = d1 + d2;
        if (first) stop = true;
        return;
      }
      if (stop) return;
    }
  }

  function phase1(depth, togo, flip, twist, slice, last) {
    if (++spent > nodes) { stop = true; return; }
    if (togo === 0) {
      if (dist1(flip, twist, slice) === 0 && (depth === 0 || !IN_MOVES2[path[depth - 1]])) startPhase2(depth);
      return;
    }
    if (dist1(flip, twist, slice) > togo) return;
    const next = NEXT1[last];
    for (let kk = 0; kk < next.length; kk++) {
      const k = rev ? next.length - 1 - kk : kk;
      const m = next[(k + shift) % next.length];
      path[depth] = m;
      phase1(depth + 1, togo - 1, T.flip[flip * 18 + m], T.twist[twist * 18 + m], (T.FRtoBR[slice * 24 * 18 + m] / 24) | 0, (m / 3) | 0);
      if (stop) return;
    }
  }

  for (let d1 = 0; d1 < bestLen && !stop; d1++) phase1(0, d1, flip0, twist0, slice0, 6);
  return { moves: best, nodes: Math.min(spent, nodes) };
}

// ------------------------------------------------------------------ rotations
// Each facelet's 3D position and outward normal, from the net in the header:
// U row 0 touches B, F row 0 touches U, D row 0 touches F, and so on.
function faceletCoords() {
  const arr = [];
  for (let f = 0; f < 6; f++) for (let r = 0; r < 3; r++) for (let c = 0; c < 3; c++) {
    let x, y, z, nx, ny, nz;
    if (f === 0) { x = c - 1; y = 1; z = r - 1; nx = 0; ny = 1; nz = 0; }
    else if (f === 1) { x = 1; y = 1 - r; z = 1 - c; nx = 1; ny = 0; nz = 0; }
    else if (f === 2) { x = c - 1; y = 1 - r; z = 1; nx = 0; ny = 0; nz = 1; }
    else if (f === 3) { x = c - 1; y = -1; z = 1 - r; nx = 0; ny = -1; nz = 0; }
    else if (f === 4) { x = -1; y = 1 - r; z = c - 1; nx = -1; ny = 0; nz = 0; }
    else { x = 1 - c; y = 1 - r; z = -1; nx = 0; ny = 0; nz = -1; }
    arr.push([x, y, z, nx, ny, nz]);
  }
  return arr;
}
const FCOORDS = faceletCoords();
const FKEY = (a) => a.join(',');
const FIDX = new Map(FCOORDS.map((v, i) => [FKEY(v), i]));

// A whole-cube rotation R (a coordinate map): returns the facelet permutation
// (newString[perm[i]] = relabelled oldString[i]) and the move map (a move of the
// rotated cube's face g is a move of the original cube's face faceMap[g]).
function rotation(R) {
  const perm = new Array(54), faceMap = {};
  for (let i = 0; i < 54; i++) {
    const [x, y, z, nx, ny, nz] = FCOORDS[i];
    perm[i] = FIDX.get(FKEY([...R(x, y, z), ...R(nx, ny, nz)]));
  }
  for (let f = 0; f < 6; f++) {
    const [, , , nx, ny, nz] = FCOORDS[f * 9 + 4];
    const [nx2, ny2, nz2] = R(nx, ny, nz);
    const nf = FCOORDS.findIndex((v) => v[3] === nx2 && v[4] === ny2 && v[5] === nz2 && v[0] === nx2 && v[1] === ny2 && v[2] === nz2);
    faceMap[(nf / 9) | 0] = f;
  }
  return { perm, faceMap };
}
// Rotate so B is up (tip forward) and so R is up (tip right); with the identity
// these are the three orientations tried.
export const ROTATIONS = [
  { name: 'orig', R: null },
  { name: 'Rx', R: (x, y, z) => [x, -z, y] },
  { name: 'Rz', R: (x, y, z) => [-y, x, z] },
];
export function rotateCube(facelets, rot) {
  const { perm, faceMap } = rotation(rot.R);
  const relabel = {};
  for (const [nf, oface] of Object.entries(faceMap)) relabel[FACES[oface]] = FACES[nf];
  const out = new Array(54);
  for (let k = 0; k < 54; k++) out[perm[k]] = relabel[facelets[k]];
  return { cube: Cube.fromFacelets(out.join('')), faceMap };
}
export const invertMoves = (moves) => moves.slice().reverse().map((m) => { const f = (m / 3) | 0, p = m % 3; return f * 3 + (p === 0 ? 2 : p === 2 ? 0 : 1); });

// Try to shorten a solution: any window of w moves whose net effect a shorter
// sequence also has is replaced by that shorter sequence (found with the solver).
export function shorten(moves, cube) {
  let M = moves.slice();
  for (const w of [6, 5, 4]) {
    let changed = true;
    while (changed) {
      changed = false;
      for (let s = 0; s + w <= M.length; s++) {
        const state = new Cube().apply(M.slice(s, s + w));
        const r = solve(state, { maxLength: w - 1, nodes: 50000, first: true });
        if (r.moves && r.moves.length < w) { M = [...M.slice(0, s), ...r.moves, ...M.slice(s + w)]; changed = true; break; }
      }
    }
  }
  return M;
}

// ------------------------------------------------------------------ best solve
export const NODES_PER_VARIANT = 3000000;
export function solveBest(cube, facelets) {
  initTables();
  // Phase A: v1 fast pass — 6 variants (3 orientations x direct/inverse) x 3,000,000 nodes.
  let best = null;
  const variants = [];
  for (const rot of ROTATIONS) {
    let target, mapBack;
    if (!rot.R) { target = cube; mapBack = (m) => m; }
    else {
      const { cube: rc, faceMap } = rotateCube(facelets, rot);
      target = rc; mapBack = (moves) => moves.map((m) => faceMap[(m / 3) | 0] * 3 + (m % 3));
    }
    for (const inv of [false, true]) {
      const tc = inv ? target.inverse() : target;
      variants.push({ tc, mapBack, inv });
      const r = solve(tc, { maxLength: 22, nodes: 3000000 });
      if (r.moves) {
        let cand = mapBack(r.moves);
        if (inv) cand = invertMoves(cand);
        if (!best || cand.length < best.length) best = cand;
      }
    }
  }
  if (!best) {
    const r = solve(cube, { maxLength: 22, first: true });
    best = r.moves ?? [];
  }
  // Phase B: heuristic-ordered deep search, only on the worst cubes, where the
  // extra nodes actually buy shorter solutions (verified on practice + fresh sets).
  // Length >= 20: ordered search, 3,000,000 nodes per variant.
  // Length == 19: ordered search, 1,000,000 nodes per variant.
  if (best.length >= 20) {
    for (const v of variants) {
      const r = solveOrdered(v.tc, { maxLength: 22, nodes: 3000000 });
      if (r.moves) {
        let cand = v.mapBack(r.moves);
        if (v.inv) cand = invertMoves(cand);
        if (cand.length < best.length) best = cand;
      }
    }
  } else if (false && best.length === 19) {  // Phase C disabled in v2-trimmed: buys little, costs ~10 s
    for (const v of variants) {
      const r = solveOrdered(v.tc, { maxLength: 22, nodes: 1000000 });
      if (r.moves) {
        let cand = v.mapBack(r.moves);
        if (v.inv) cand = invertMoves(cand);
        if (cand.length < best.length) best = cand;
      }
    }
  }
  return shorten(best, cube);
}

// Helpers for the dist-ordered search (same tables as solve()).
const N_SLICE_O = 495, N_SLICE2_O = 24;
const cornerParityO = (cube) => {
  let s = 0;
  for (let i = 7; i >= 1; i--) for (let j = i - 1; j >= 0; j--) if (cube.cp[j] > cube.cp[i]) s++;
  return s % 2;
};
const dist1O = (flip, twist, slice) => Math.max(T.sliceFlip[N_SLICE_O * flip + slice], T.sliceTwist[N_SLICE_O * twist + slice]);
const dist2O = (urtodf, urftodlf, frtobr, parity) =>
  Math.max(T.sliceURtoDFParity[(N_SLICE2_O * urtodf + frtobr) * 2 + parity], T.sliceURFtoDLFParity[(N_SLICE2_O * urftodlf + frtobr) * 2 + parity]);

export function solveOrdered(cube, { maxLength = 22, nodes = Infinity, first = false } = {}) {
  initTables();
  const flip0 = COORD.flip.get(cube), twist0 = COORD.twist.get(cube);
  const frtobr0 = COORD.FRtoBR.get(cube), slice0 = (frtobr0 / 24) | 0;
  const parity0 = cornerParityO(cube);
  const urftodlf0 = COORD.URFtoDLF.get(cube), urtoul0 = COORD.URtoUL.get(cube), ubtodf0 = COORD.UBtoDF.get(cube);
  const path = new Int8Array(64);
  let best = null, bestLen = maxLength + 1, spent = 0, stop = false;

  // per-depth scratch: 64 depths x 18 children
  const kd = new Int32Array(64 * 18);   // key = dist*32 + move (for sorting)
  const km = new Int32Array(64 * 18);
  const k1 = new Int32Array(64 * 18), k2 = new Int32Array(64 * 18), k3 = new Int32Array(64 * 18), k4 = new Int32Array(64 * 18);
  const idx = new Int32Array(64 * 18);

  // insertion sort idx[0..n) by kd[base+i]
  function sortKids(base, n) {
    for (let i = 0; i < n; i++) idx[base + i] = i;
    for (let i = 1; i < n; i++) {
      const t = idx[base + i], tk = kd[base + t];
      let j = i - 1;
      while (j >= 0 && kd[base + idx[base + j]] > tk) { idx[base + j + 1] = idx[base + j]; j--; }
      idx[base + j + 1] = t;
    }
  }

  function phase2(depth, togo, urtodf, urftodlf, frtobr, parity, last, d) {
    if (++spent > nodes) { stop = true; return false; }
    if (togo === 0) return d === 0;
    if (d > togo) return false;
    const next = NEXT2[last];
    const base = depth * 18;
    let n = 0;
    for (let k = 0; k < next.length; k++) {
      const m = next[k];
      const u2 = T.URtoDF[urtodf * 18 + m], c2 = T.URFtoDLF[urftodlf * 18 + m];
      const f2 = T.FRtoBR[frtobr * 18 + m], p2 = PARITY_MOVE[parity][m];
      const d2 = dist2O(u2, c2, f2, p2);
      if (d2 <= togo - 1) {
        kd[base + n] = d2 * 32 + m; km[base + n] = m;
        k1[base + n] = u2; k2[base + n] = c2; k3[base + n] = f2; k4[base + n] = p2;
        n++;
      }
    }
    sortKids(base, n);
    for (let ii = 0; ii < n; ii++) {
      const i = base + idx[base + ii];
      path[depth] = km[i];
      if (phase2(depth + 1, togo - 1, k1[i], k2[i], k3[i], k4[i], (km[i] / 3) | 0, (kd[i] / 32) | 0)) return true;
      if (stop) return false;
    }
    return false;
  }

  function startPhase2(d1) {
    let urftodlf = urftodlf0, frtobr = frtobr0, parity = parity0, urtoul = urtoul0, ubtodf = ubtodf0;
    for (let i = 0; i < d1; i++) {
      const m = path[i];
      urftodlf = T.URFtoDLF[urftodlf * 18 + m]; frtobr = T.FRtoBR[frtobr * 18 + m];
      parity = PARITY_MOVE[parity][m]; urtoul = T.URtoUL[urtoul * 18 + m]; ubtodf = T.UBtoDF[ubtodf * 18 + m];
    }
    const urtodf = T.merge[urtoul * 336 + ubtodf];
    const last = d1 === 0 ? 6 : (path[d1 - 1] / 3) | 0;
    const d2min = dist2O(urtodf, urftodlf, frtobr, parity);
    for (let d2 = d2min; d1 + d2 < bestLen; d2++) {
      if (phase2(d1, d2, urtodf, urftodlf, frtobr, parity, last, d2min)) {
        best = Array.from(path.subarray(0, d1 + d2)); bestLen = d1 + d2;
        if (first) stop = true;
        return;
      }
      if (stop) return;
    }
  }

  function phase1(depth, togo, flip, twist, slice, last, d) {
    if (++spent > nodes) { stop = true; return; }
    if (togo === 0) {
      if (d === 0 && (depth === 0 || !IN_MOVES2[path[depth - 1]])) startPhase2(depth);
      return;
    }
    if (d > togo) return;
    const next = NEXT1[last];
    const base = depth * 18;
    let n = 0;
    for (let k = 0; k < next.length; k++) {
      const m = next[k];
      const f2 = T.flip[flip * 18 + m], t2 = T.twist[twist * 18 + m];
      const s2 = (T.FRtoBR[slice * 24 * 18 + m] / 24) | 0;
      const d2 = dist1O(f2, t2, s2);
      if (d2 <= togo - 1) {
        kd[base + n] = d2 * 32 + m; km[base + n] = m;
        k1[base + n] = f2; k2[base + n] = t2; k3[base + n] = s2;
        n++;
      }
    }
    sortKids(base, n);
    for (let ii = 0; ii < n; ii++) {
      const i = base + idx[base + ii];
      path[depth] = km[i];
      phase1(depth + 1, togo - 1, k1[i], k2[i], k3[i], (km[i] / 3) | 0, (kd[i] / 32) | 0);
      if (stop) return;
    }
  }

  for (let d1 = 0; d1 < bestLen && !stop; d1++) phase1(0, d1, flip0, twist0, slice0, 6, dist1O(flip0, twist0, slice0));
  return { moves: best, nodes: Math.min(spent, nodes) };
}

// ------------------------------------------------------------------ driver
function main() {
  const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
  const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
  initTables();
  for (const id of readdirSync(I).sort()) {
    const facelets = readFileSync(join(I, id, 'cube.txt'), 'utf8').trim();
    const cube = Cube.fromFacelets(facelets);
    if (cube === null) throw new Error(`${id}/cube.txt names no cube`);
    const moves = solveBest(cube, facelets);
    if (!cube.clone().apply(moves).isSolved()) throw new Error(`${id}: solution does not solve the cube`);
    mkdirSync(join(O, id), { recursive: true });
    writeFileSync(join(O, id, 'solution.txt'), moves.map(moveName).join(' ') + '\n');
  }
}


export const TABLES = T;
export const COORDS = COORD;
export const NEXT1A = NEXT1;
export const NEXT2A = NEXT2;
export const MOVES2A = MOVES2;
export const IN_MOVES2A = IN_MOVES2;
export const PARITY_MOVEA = PARITY_MOVE;

main();
