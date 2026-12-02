import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const IN = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUT = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const U = 0, F = 1, E = 2;

let WORK = 0;

function parse(txt) {
  const lines = txt.split('\n').filter((l) => l.length > 0);
  const [w, h] = lines[0].split(' ').map(Number);
  const rows = [], cols = [];
  for (let y = 0; y < h; y++) rows.push(lines[1 + y] === '0' ? [] : lines[1 + y].split(' ').map(Number));
  for (let x = 0; x < w; x++) cols.push(lines[1 + h + x] === '0' ? [] : lines[1 + h + x].split(' ').map(Number));
  return { w, h, rows, cols };
}

function dp(clue, cells, n) {
  const k = clue.length, W = n + 1, W2 = n + 2;
  const eb = new Int32Array(n + 1), fb = new Int32Array(n + 1);
  for (let i = 0; i < n; i++) {
    eb[i + 1] = eb[i] + (cells[i] === E ? 1 : 0);
    fb[i + 1] = fb[i] + (cells[i] === F ? 1 : 0);
  }
  const fwd = new Uint8Array((k + 1) * W);
  for (let i = 0; i <= n; i++) fwd[i] = fb[i] === 0 ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1], base = j * W, pbase = base - W;
    for (let i = 1; i <= n; i++) {
      let ok = fwd[base + i - 1] === 1 && cells[i - 1] !== F;
      const s = i - len;
      if (!ok && s >= 0 && eb[i] - eb[s] === 0) {
        if (j === 1) ok = fwd[s] === 1;
        else ok = s >= 1 && cells[s - 1] !== F && fwd[pbase + s - 1] === 1;
      }
      fwd[base + i] = ok ? 1 : 0;
    }
  }
  if (fwd[k * W + n] !== 1) return null;
  const bwd = new Uint8Array((k + 1) * W2);
  for (let i = 0; i <= n; i++) bwd[k * W2 + i] = fb[n] - fb[i] === 0 ? 1 : 0;
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j], base = j * W2, nbase = base + W2;
    for (let i = n - 1; i >= 0; i--) {
      let ok = cells[i] !== F && bwd[base + i + 1] === 1;
      const e = i + len;
      if (!ok && e <= n && eb[e] - eb[i] === 0) {
        if (j === k - 1) ok = bwd[k * W2 + e] === 1;
        else ok = e < n && cells[e] !== F && bwd[nbase + e + 1] === 1;
      }
      bwd[base + i] = ok ? 1 : 0;
    }
  }
  return { k, W, W2, fwd, bwd, eb };
}

function lineSolve(clue, cells, out, n) {
  WORK++;
  const d = dp(clue, cells, n);
  if (!d) return -1;
  const { k, W, W2, fwd, bwd } = d;
  const canEmpty = new Uint8Array(n);
  for (let c = 0; c < n; c++) {
    if (cells[c] === F) continue;
    for (let j = 0; j <= k; j++) {
      if (fwd[j * W + c] === 1 && bwd[j * W2 + c + 1] === 1) { canEmpty[c] = 1; break; }
    }
  }
  const mark = new Int32Array(n + 1);
  for (let j = 0; j < k; j++) {
    const len = clue[j], base = j * W, nbase = j * W2 + W2;
    for (let s = 0; s + len <= n; s++) {
      if (d.eb[s + len] - d.eb[s] !== 0) continue;
      const left = j === 0 ? fwd[s] === 1 : s >= 1 && cells[s - 1] !== F && fwd[base + s - 1] === 1;
      if (!left) continue;
      const e = s + len;
      const right = j === k - 1 ? bwd[k * W2 + e] === 1 : e < n && cells[e] !== F && bwd[nbase + e + 1] === 1;
      if (!right) continue;
      mark[s]++;
      mark[e]--;
    }
  }
  let run = 0, changed = 0;
  for (let c = 0; c < n; c++) {
    run += mark[c];
    const f = run > 0, em = canEmpty[c] === 1;
    if (!f && !em) return -1;
    const v = f && em ? U : f ? F : E;
    if (v !== cells[c]) changed = 1;
    out[c] = v;
  }
  return changed;
}

function prop(p, g, dirtyRows, dirtyCols) {
  const { w, h, rows, cols } = p;
  const rb = new Uint8Array(w), ro = new Uint8Array(w);
  const cb = new Uint8Array(h), co = new Uint8Array(h);
  const rd = dirtyRows ?? new Uint8Array(h).fill(1), cd = dirtyCols ?? new Uint8Array(w).fill(1);
  let unknown = 0;
  for (let i = 0; i < g.length; i++) if (g[i] === U) unknown++;
  let more = 1;
  while (more && unknown) {
    more = 0;
    for (let y = 0; y < h; y++) {
      if (!rd[y]) continue;
      rd[y] = 0;
      let un = 0;
      for (let x = 0; x < w; x++) { rb[x] = g[y * w + x]; if (rb[x] === U) un++; }
      const ch = lineSolve(rows[y], rb, ro, w);
      if (ch < 0) return -1;
      if (ch) for (let x = 0; x < w; x++) if (ro[x] !== rb[x]) { g[y * w + x] = ro[x]; cd[x] = 1; more = 1; if (ro[x] !== U) unknown--; }
    }
    for (let x = 0; x < w; x++) {
      if (!cd[x]) continue;
      cd[x] = 0;
      let un = 0;
      for (let y = 0; y < h; y++) { cb[y] = g[y * w + x]; if (cb[y] === U) un++; }
      const ch = lineSolve(cols[x], cb, co, h);
      if (ch < 0) return -1;
      if (ch) for (let y = 0; y < h; y++) if (co[y] !== cb[y]) { g[y * w + x] = co[y]; rd[y] = 1; more = 1; if (co[y] !== U) unknown--; }
    }
  }
  return unknown;
}

function trial(p, g, cell, value) {
  const h = Uint8Array.from(g);
  h[cell] = value;
  const dr = new Uint8Array(p.h), dc = new Uint8Array(p.w);
  dr[(cell / p.w) | 0] = 1;
  dc[cell % p.w] = 1;
  const r = prop(p, h, dr, dc);
  return { g: h, r };
}

function probe(p, g, budget) {
  let r = prop(p, g);
  if (r <= 0) return r;
  for (let moved = true; moved;) {
    moved = false;
    for (let cell = 0; cell < g.length; cell++) {
      if (g[cell] !== U) continue;
      if (WORK > budget) return r;
      const a = trial(p, g, cell, F);
      if (a.r === 0) { g.set(a.g); return 0; }
      const b = trial(p, g, cell, E);
      if (b.r === 0) { g.set(b.g); return 0; }
      if (a.r < 0 && b.r < 0) return -1;
      if (a.r < 0) { g.set(b.g); moved = true; continue; }
      if (b.r < 0) { g.set(a.g); moved = true; continue; }
      let ch = 0;
      for (let i = 0; i < g.length; i++) {
        if (g[i] === U && a.g[i] !== U && a.g[i] === b.g[i]) { g[i] = a.g[i]; ch = 1; }
      }
      if (ch) {
        moved = true;
        r = prop(p, g);
        if (r <= 0) return r;
      }
    }
  }
  return r;
}

function pickCell(p, g) {
  const { w, h } = p;
  let best = -1, bestN = Infinity;
  for (let y = 0; y < h; y++) {
    let n = 0, first = -1;
    for (let x = 0; x < w; x++) if (g[y * w + x] === U) { n++; if (first < 0) first = y * w + x; }
    if (n > 0 && n < bestN) { bestN = n; best = first; }
  }
  for (let x = 0; x < w; x++) {
    let n = 0, first = -1;
    for (let y = 0; y < h; y++) if (g[y * w + x] === U) { n++; if (first < 0) first = y * w + x; }
    if (n > 0 && n < bestN) { bestN = n; best = first; }
  }
  return best;
}

function dfs(p, g, budget) {
  if (WORK > budget) return null;
  const cell = pickCell(p, g);
  if (cell < 0) return g;
  for (const v of [F, E]) {
    if (WORK > budget) return null;
    const t = trial(p, g, cell, v);
    if (t.r < 0) continue;
    if (t.r === 0) return t.g;
    const out = dfs(p, t.g, budget);
    if (out) return out;
  }
  return null;
}

function solve(p, budget) {
  const g = new Uint8Array(p.w * p.h);
  const r = probe(p, g, budget);
  if (r === 0) return g;
  if (r < 0 || WORK > budget) return null;
  let unk = 0;
  for (let i = 0; i < g.length; i++) if (g[i] === U) unk++;
  if (unk > 400) return null;
  return dfs(p, g, budget);
}

const ids = readdirSync(IN).sort();
const jobs = ids.map((id) => ({ id, p: parse(readFileSync(join(IN, id, 'puzzle.txt'), 'utf8')) }));
jobs.sort((a, b) => a.p.w * a.p.h - b.p.w * b.p.h);
const TOTAL = +(process.env.NG_WORK ?? 600000);
const solved = {};
for (let i = 0; i < jobs.length; i++) {
  const job = jobs[i];
  const share = Math.floor((TOTAL - WORK) / (jobs.length - i));
  let budget = WORK + Math.max(3000, share);
  if (job.p.w * job.p.h > 2500) budget = Math.min(budget, WORK + 20000);
  solved[job.id] = solve(job.p, budget);
}
for (const job of jobs) {
  const g = solved[job.id];
  mkdirSync(join(OUT, job.id), { recursive: true });
  const row = new Array(job.p.w);
  const out = [];
  for (let y = 0; y < job.p.h; y++) {
    for (let x = 0; x < job.p.w; x++) row[x] = g && g[y * job.p.w + x] === F ? '#' : '.';
    out.push(row.join(''));
  }
  writeFileSync(join(OUT, job.id, 'solution.txt'), out.join('\n') + '\n');
}