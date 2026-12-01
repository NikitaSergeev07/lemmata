// Theorem 4 in the plane: Frank–Wolfe with exact line search on the ℓ_p ball for
// f(x) = ‖x − e₁‖². Write x = (1 − u, w) and y = |w|/u^{1+α} with α = (p − 1)/p. From the slow
// start x₀ = (1 − u₀, (C_p + D_p u₀) u₀^{1+α}) the scaled variable y_t stays near C_p
// (Proposition 13), and h_t·t^{p/(p−1)} tends to ((p+1)/p)² (p/(4(p−1)))^{p/(p−1)} (Theorem 4) for
// the primal gap h_t. One step multiplies a deviation of y from C_p by F′(C_p) = −2/(p − 1) in the
// limit u → 0: for p > 3 the slow regime attracts, p = 3 is the boundary case, and for p < 3 it
// repels, so the theorems need p ≥ 3. Everything runs in the browser in 64-bit floats and uses only
// model.get/set/on (no kernel). An illustration, not part of the formal check.

export const T_MAX = 100000;
export const EXPONENTS = [2.5, 3, 4, 6, 10];
export const STARTS = [0.3, 0.1, 0.01];

// The constants of the entry: q = p/(p−1), α, C_p, D_p, the limit of Theorem 4, and F′(C_p).
export function constants(p) {
  const q = p / (p - 1), alpha = (p - 1) / p, C = (p / (p + 1)) ** (1 / q);
  return { q, alpha, beta: q, C, D: (C * (p - 1) * (3 * p + 1)) / (2 * p * (p + 1) ** 2),
    limit: ((p + 1) / p) ** 2 * (p / (4 * (p - 1))) ** q, slope: -2 / (p - 1) };
}

export const inBall = (p, x) => Math.abs(x[0]) ** p + Math.abs(x[1]) ** p <= 1;

export function slowStart(p, u0) {
  const { C, D, alpha } = constants(p);
  return [1 - u0, (C + D * u0) * u0 ** (1 + alpha)];
}

// The oracle of B_p (Lemma 6) for the gradient 2(x − e₁) = (−2u, 2w).
export function atom(p, x) {
  const q = p / (p - 1), u = 1 - x[0], w = x[1];
  const M = (Math.abs(u) ** q + Math.abs(w) ** q) ** (1 / q);
  if (M === 0) return [1, 0];
  return [(Math.sign(u) * Math.abs(u) ** (q - 1)) / M ** (q - 1), (-Math.sign(w) * Math.abs(w) ** (q - 1)) / M ** (q - 1)];
}

// A run from x: the primal gaps h_t, the scaled variables y_t, and the first iterates.
export function run(p, x, steps = T_MAX, keep = 400) {
  const { alpha } = constants(p), H = new Float64Array(steps + 1), Y = new Float64Array(steps + 1);
  const pts = [];
  let [a, b] = x;
  for (let t = 0; t <= steps; t++) {
    const u = 1 - a;
    H[t] = u * u + b * b; Y[t] = u > 0 ? Math.abs(b) / u ** (1 + alpha) : NaN;
    if (t <= keep) pts.push([a, b]);
    if (H[t] === 0) { Y.fill(NaN, t); break; }
    const v = atom(p, [a, b]), d1 = v[0] - a, d2 = v[1] - b, dd = d1 * d1 + d2 * d2;
    if (dd === 0) { H.fill(H[t], t); Y.fill(Y[t], t); break; }
    const g = Math.min(1, Math.max(0, (u * d1 - b * d2) / dd)); // the exact step
    a += g * d1; b += g * d2;
  }
  return { H, Y, pts };
}

// The first time the scaled variable is farther than `tol` from C_p, or −1.
export function leaves(p, Y, tol = 0.2) {
  const { C } = constants(p);
  for (let t = 0; t < Y.length; t++) if (!(Math.abs(Y[t] - C) <= tol)) return t;
  return -1;
}

// --- math in the widget ---
// Text may contain TeX between dollar signs. In HTML it is typeset by KaTeX, in the version of
// the page's stylesheet and loaded once per page, as the catalog does; a widget lives in a shadow
// root and needs the stylesheet again. Both come from where the page has that stylesheet: the
// site itself (2026-12-01: pages load nothing from other sites), or jsDelivr with an unpatched
// theme, as in a local preview. Without the stylesheet, the formulas stay text. On a canvas, mathText draws the subset of TeX used here
// (letters, digits, sub- and superscripts, a few symbols) in KaTeX's fonts. A widget is one
// self-contained module, so this block is repeated in every widget of the Frank–Wolfe entries;
// tests/widget-math.mjs checks that the copies agree.

const KATEX_SRI = {
  css: "sha384-MlJdn/WNKDGXveldHDdyRP1R4CTHr3FeuDNfhsLPYrq2t0UBkUdK2jyTnXPEK1NQ",
  js: "sha384-VQ8d8WVFw0yHhCk5E8I86oOhv48xLpnDZx5T9GogA/Y84DcCKWXDmSDfn13bzFZY",
};
const SYMBOLS = { le: "≤", ge: "≥", in: "∈", approx: "≈", to: "→", cdot: "·", times: "×", star: "⋆", ell: "ℓ",
  infty: "∞", nabla: "∇", sum: "∑", dots: "…", "|": "‖", ",": "\u2009", gamma: "γ", delta: "δ", varepsilon: "ε",
  eta: "η", theta: "θ", kappa: "κ", mu: "μ" };

// TeX as plain text, for the moment before KaTeX has loaded (or if it cannot be loaded).
const plainMath = (tex) => tex.replace(/\\([a-zA-Z]+|.)/g, (_, c) => SYMBOLS[c] ?? "")
  .replace(/([_^])\{([^{}]*)\}/g, (_, s, g) => (g.length > 1 ? `${s}(${g})` : s + g)).replace(/[{}]/g, "").replace(/-/g, "−");

// A number in scientific notation: [mantissa, exponent], or [text, null] when it needs no power of ten.
const sciParts = (x, digits) => {
  if (!Number.isFinite(x)) return ["–", null];
  const [m, e] = x.toExponential(digits - 1).split("e").map((part, i) => (i ? Number(part) : part));
  if (x === 0) return ["0", null];
  if (e >= -3 && e < digits) return [x.toPrecision(digits), null]; // a plain decimal
  return e >= digits && e <= 3 ? [String(Number(x.toPrecision(digits))), null] : [m === "1" ? "" : m, e];
};
// … as TeX, and as the content of an element whose value changes often (no KaTeX for that).
const texNumber = (x, digits = 2) => { const [m, e] = sciParts(x, digits); return e === null ? m : `${m && m + " \\cdot "}10^{${e}}`; };
function showNumber(el, x, digits = 2) {
  const [m, e] = sciParts(x, digits), sup = el.ownerDocument.createElement("sup");
  sup.textContent = String(e).replace("-", "−");
  el.replaceChildren(...(e === null ? [m.replace("-", "−")] : [`${m && m.replace("-", "−") + "·"}10`, sup]));
}

// mathKit(box, redraw) returns typeset(el, text), which fills an element: $…$ is math, and {name}
// is a slot whose text changes later; it returns the slots by name. `redraw` is called once the
// fonts for the canvas are there.
function mathKit(box, redraw) {
  const doc = box.ownerDocument, win = doc.defaultView, waiting = new Set();
  const load = (tag, attrs, parent) => new Promise((ok, no) => {
    const e = Object.assign(doc.createElement(tag), attrs, { crossOrigin: "anonymous", onload: ok, onerror: no });
    parent.append(e);
  });
  const sheet = [...doc.querySelectorAll('link[rel="stylesheet"]')].find((l) => /katex[@-]0\.15\.2\/(dist\/)?katex\.min\.css$/.test(l.href));
  const katex = sheet?.href.slice(0, -".css".length);
  if (katex) load("link", { rel: "stylesheet", href: `${katex}.css`, integrity: KATEX_SRI.css }, box).catch(() => {});
  Promise.all(["italic 13px KaTeX_Math", "13px KaTeX_Main"].map((f) => doc.fonts?.load(f))).then(redraw, () => {});
  const render = (span) => { try { win.katex.render(span.dataset.tex, span, { throwOnError: false }); } catch { /* stays text */ } };
  if (!win.katex && katex) {
    win.lemmataKatex ??= load("script", { src: `${katex}.js`, integrity: KATEX_SRI.js }, doc.head);
    win.lemmataKatex.then(() => { for (const span of waiting) if (span.isConnected) render(span); waiting.clear(); }, () => {});
  }
  return (el, text) => {
    const slots = {};
    el.replaceChildren(...String(text).split(/(\$[^$]*\$|\{\w+\})/).filter(Boolean).map((part) => {
      if (part[0] === "{" && part.at(-1) === "}") return (slots[part.slice(1, -1)] = doc.createElement("span"));
      if (part[0] !== "$") return part;
      const span = doc.createElement("span");
      span.dataset.tex = part.slice(1, -1); span.textContent = plainMath(span.dataset.tex);
      if (win.katex) render(span); else waiting.add(span);
      return span;
    }));
    return slots;
  };
}

// The pieces of a TeX fragment for a canvas, [{ s, font, x, dy }], and the total width.
function layoutMath(ctx, tex, size) {
  const runs = [];
  const font = (italic, px) => `${italic ? "italic " : ""}${px}px ${italic ? "KaTeX_Math" : "KaTeX_Main, KaTeX_Size1"}, "Times New Roman", serif`;
  const put = (s, italic, px, x, dy) => { ctx.font = font(italic, px); runs.push({ s, font: ctx.font, x, dy }); return ctx.measureText(s).width; };
  const atom = (src, i) => { // an argument: one token or a braced group; returns [source, next index]
    if (src[i] !== "{") { const m = /^\\([a-zA-Z]+|.)|^./.exec(src.slice(i)) ?? [""]; return [m[0], i + m[0].length]; }
    let depth = 0, j = i;
    do { if (src[j] === "{") depth++; if (src[j] === "}") depth--; j++; } while (depth && j < src.length);
    return [src.slice(i + 1, j - 1), j];
  };
  const go = (src, px, x0, dy, spaced) => { // lays out src from x0; returns the end
    let x = x0, i = 0, scripts = null, operand = false; // scripts: where the scripts of the last base start
    while (i < src.length) {
      let c = src[i], italic = false;
      if (c === " ") { i++; continue; }
      if (c === "_" || c === "^") {
        const start = scripts ?? x, [arg, next] = atom(src, i + 1);
        x = Math.max(x, go(arg, px * 0.7, start + px * 0.03, dy + (c === "_" ? 0.22 : -0.42) * px, false));
        scripts = start; i = next; continue;
      }
      scripts = null;
      if (c === "{") { const [arg, next] = atom(src, i); x = go(arg, px, x, dy, spaced); i = next; operand = true; continue; }
      if (c === "\\") {
        const m = /^\\([a-zA-Z]+|.)/.exec(src.slice(i)); i += m[0].length;
        if (m[1] === "text") { const [arg, next] = atom(src, i); x += put(arg, false, px, x, dy); i = next; operand = true; continue; }
        c = SYMBOLS[m[1]] ?? ""; italic = /[α-ω]/.test(c) || c === "ℓ";
      } else { i++; c = { "-": "−", "*": "∗" }[c] ?? c; italic = /[a-zA-Z]/.test(c); }
      if (!c) continue;
      // spaces around relations, and around binary operators (a sign after an operator has none)
      const gap = !spaced ? 0 : /[=≤≥<>∈≈→]/.test(c) ? 0.28 : /[+−·]/.test(c) && operand ? 0.2 : 0;
      x += gap * px; x += put(c, italic, px, x, dy); x += (c === "∑" ? 0.17 : gap) * px;
      operand = !/[=≤≥<>∈≈→+−·(/,\u2009]/.test(c);
    }
    return x;
  };
  return { runs, width: go(tex, size, 0, 0, true) };
}

// Draws text with $…$ on a canvas at (x, y), in the current fill style; returns its width.
function mathText(ctx, text, x, y, { size = 11, align = "left", family = "sans-serif" } = {}) {
  const pieces = String(text).split("$").map((part, i) => {
    if (i % 2) return layoutMath(ctx, part, Math.round(size * 1.18));
    ctx.font = `${size}px ${family}`;
    return { runs: [{ s: part, font: ctx.font, x: 0, dy: 0 }], width: ctx.measureText(part).width };
  });
  const width = pieces.reduce((w, p) => w + p.width, 0);
  let at = x - (align === "right" ? width : align === "center" ? width / 2 : 0);
  const saved = ctx.textAlign; ctx.textAlign = "left";
  for (const p of pieces) { for (const r of p.runs) { ctx.font = r.font; ctx.fillText(r.s, at + r.x, y + r.dy); } at += p.width; }
  ctx.textAlign = saved;
  return width;
}
// --- end of the math block ---

// --- drawing ---

const RED = "#d1495b", TEAL = "#2a9d8f", GRAY = "rgba(136,136,136,0.7)";
const ZOOMS = { ball: { name: "ball", c: [0, 0], h: 1.25 }, near: { name: "near $e_1$", c: [0.8, 0], h: 0.25 } };
const CHARTS = { scaled: "scaled gap", gap: "primal gap", tracking: "tracking" };
const clamp = (v, a, b) => Math.min(b, Math.max(a, v));
const decade = (e) => (e >= 0 && e < 4 ? `$${10 ** e}$` : `$10^{${e}}$`); // a tick label
const GAP = "\u00a0\u00a0 "; // between the entries of the status line; a line may break after it
// the times at which the curves are drawn: every step up to 100, then logarithmically spaced
const TIMES = [...new Set(Array.from({ length: 700 }, (_, k) => Math.round(T_MAX ** (k / 699))))];

function el(tag, cls, text) {
  const e = document.createElement(tag);
  if (cls) e.className = cls;
  if (text !== undefined) e.textContent = text;
  return e;
}

function setupCanvas(canvas, w, h) {
  const r = window.devicePixelRatio || 1;
  canvas.width = w * r; canvas.height = h * r;
  const ctx = canvas.getContext("2d"); ctx.setTransform(r, 0, 0, r, 0, 0);
  return ctx;
}

function render({ model, el: root }) {
  const box = el("div", "lemmata-cv");
  const typeset = mathKit(box, () => S && draw());
  const controls = el("div", "cv-controls");
  const btns = {};
  const group = (label, key, options) => {
    const g = el("div", "cv-group"), title = el("span", "cv-label");
    typeset(title, label); g.append(title);
    for (const [value, name] of options) {
      const b = el("button", "cv-btn"); b.type = "button"; typeset(b, name);
      b.addEventListener("click", () => model.set(key, value));
      g.append(b); btns[`${key}:${value}`] = b;
    }
    controls.append(g); return g;
  };
  group("Exponent $p$", "p", EXPONENTS.map((p) => [p, `$${p}$`]));
  group("Slow start $u_0$", "u0", STARTS.map((u) => [u, `$${u}$`]));
  group("Chart", "chart", Object.entries(CHARTS));
  const gView = group("View", "zoom", Object.entries(ZOOMS).map(([k, z]) => [k, z.name]));
  const play = el("button", "cv-btn", "pause"); play.type = "button";
  const restart = el("button", "cv-btn", "restart"); restart.type = "button";
  gView.append(play, restart);
  const panes = el("div", "cv-panes");
  const geo = el("canvas", "cv-geo"), chart = el("canvas", "cv-chart");
  panes.append(geo, chart);
  const stats = el("p", "cv-stats"), verdict = el("p", "cv-verdict");
  box.append(controls, panes, stats, verdict);
  root.append(box);
  const gctx = setupCanvas(geo, 300, 300), cctx = setupCanvas(chart, 370, 300);
  const fans = {}; // the slow-start runs for all exponents, by u₀
  let S = null, slots = {}, t = 1, playing = true, raf = null;
  const fg = () => getComputedStyle(root).color || "#333";
  const get = (key, fallback, allowed) => {
    const v = model.get(key);
    return (allowed ? allowed.includes(v) : typeof v === "number" && Number.isFinite(v)) ? v : fallback;
  };
  const zoom = () => ZOOMS[get("zoom", "ball", Object.keys(ZOOMS))];
  const X = (u) => { const z = zoom(); return ((u - z.c[0] + z.h) / (2 * z.h)) * 300; };
  const Y = (w) => { const z = zoom(); return ((z.c[1] + z.h - w) / (2 * z.h)) * 300; };

  function start() {
    const p = get("p", 4, EXPONENTS), u0 = get("u0", 0.1, STARTS), K = constants(p);
    fans[u0] ??= Object.fromEntries(EXPONENTS.map((e) => [e, run(e, slowStart(e, u0))]));
    let x0 = [get("ux", -0.5), get("uy", 0.6)];
    const size = (Math.abs(x0[0]) ** p + Math.abs(x0[1]) ** p) ** (1 / p);
    if (size > 0.98) x0 = [(x0[0] / size) * 0.98, (x0[1] / size) * 0.98];
    S = { p, u0, K, slow: fans[u0][p], user: run(p, x0) };
    const kind = get("chart", "scaled", Object.keys(CHARTS));
    const state = { p, u0, chart: kind, zoom: get("zoom", "ball", Object.keys(ZOOMS)) };
    for (const [key, b] of Object.entries(btns)) {
      const [k, value] = key.split(":");
      b.setAttribute("aria-pressed", String(state[k]) === value ? "true" : "false");
    }
    slots = typeset(stats, kind === "tracking"
      ? `$t$ = {t}${GAP}$y_t$: slow start {slow} · from $x_0$ {user} · $C_p$ = ${K.C.toFixed(4)}`
      : `$t$ = {t}${GAP}$h_t\\,t^{p/(p-1)}$: slow start {slow} · from $x_0$ {user} · limit ${K.limit.toFixed(4)}`);
    const end = (R) => R.H[T_MAX] * T_MAX ** K.beta, mult = `$-2/(p-1) = ${K.slope.toFixed(2)}$`;
    const yours = Math.abs(end(S.user) / K.limit - 1) < 0.03
      ? " The run from your $x_0$ (green) reaches the same level."
      : ` The run from your $x_0$ (green) is at $${texNumber(end(S.user))}$ after $10^5$ steps.`;
    const tracks = `From the slow start (red), $y_t$ stays near $C_p = ${K.C.toFixed(4)}$ (Proposition 13) and ` +
      `$h_t\\,t^{p/(p-1)}$ tends to $${K.limit.toFixed(4)}$ (Theorem 4).`;
    typeset(verdict, p > 3
      ? `$p = ${p}$: near the slow regime one step multiplies a deviation of $y$ from $C_p$ by about ${mult}, so the regime attracts. ${tracks}${yours}`
      : p === 3
        ? `$p = 3$ is the boundary case: the multiplier ${mult} gives no attraction, which comes from the next order in $u$. ${tracks}${yours}`
        : `$p = ${p}$ is outside Theorems 4 and 5: the multiplier ${mult} has modulus above one, so the slow regime repels. ` +
          `The run from the slow start (red) leaves it at $t = ${leaves(p, S.slow.Y)}$ and is at $${texNumber(end(S.slow))}$ after $10^5$ steps, ` +
          `far below the value $${K.limit.toFixed(4)}$ of the formula.${yours}`);
    t = 1;
    draw();
  }

  function drawGeometry() {
    const ctx = gctx, { p } = S;
    ctx.clearRect(0, 0, 300, 300);
    ctx.beginPath();
    for (let k = 0; k <= 240; k++) {
      const a = (2 * Math.PI * k) / 240, c = Math.cos(a), s = Math.sin(a);
      (k ? ctx.lineTo : ctx.moveTo).call(ctx, X(Math.sign(c) * Math.abs(c) ** (2 / p)), Y(Math.sign(s) * Math.abs(s) ** (2 / p)));
    }
    ctx.fillStyle = "rgba(136,136,136,0.16)"; ctx.fill();
    ctx.strokeStyle = "rgba(136,136,136,0.8)"; ctx.lineWidth = 1.2; ctx.stroke();
    for (const [R, color] of [[S.user, TEAL], [S.slow, RED]]) {
      const n = Math.min(t, R.pts.length - 1), x = R.pts[n], v = atom(p, x);
      ctx.strokeStyle = color; ctx.fillStyle = color; ctx.lineWidth = 1; ctx.globalAlpha = 0.8;
      ctx.beginPath();
      for (let i = 0; i <= n; i++) (i ? ctx.lineTo : ctx.moveTo).call(ctx, X(R.pts[i][0]), Y(R.pts[i][1]));
      ctx.stroke();
      ctx.setLineDash([3, 3]); ctx.globalAlpha = 0.45; ctx.beginPath(); ctx.moveTo(X(x[0]), Y(x[1]));
      ctx.lineTo(X(v[0]), Y(v[1])); ctx.stroke(); ctx.setLineDash([]);
      ctx.globalAlpha = 1;
      ctx.beginPath(); ctx.arc(X(x[0]), Y(x[1]), 3.2, 0, 2 * Math.PI); ctx.fill();
    }
    ctx.strokeStyle = fg(); ctx.fillStyle = fg(); ctx.lineWidth = 1.5;
    const u = S.user.pts[0];
    ctx.beginPath(); ctx.moveTo(X(u[0]) - 5, Y(u[1]) - 5); ctx.lineTo(X(u[0]) + 5, Y(u[1]) + 5);
    ctx.moveTo(X(u[0]) - 5, Y(u[1]) + 5); ctx.lineTo(X(u[0]) + 5, Y(u[1]) - 5); ctx.stroke();
    mathText(ctx, "$x_0$", X(u[0]) + 7, Y(u[1]) - 6, { size: 12 });
    ctx.beginPath(); ctx.arc(X(1), Y(0), 3.5, 0, 2 * Math.PI); ctx.fill();
    mathText(ctx, "$e_1$", X(1) + 6, Y(0) - 7, { size: 12 });
  }

  function drawChart() {
    const ctx = cctx, W = 370, Hh = 300, ml = 40, mr = 16, mt = 10, mb = 30;
    const kind = get("chart", "scaled", Object.keys(CHARTS)), { p, K } = S;
    ctx.clearRect(0, 0, W, Hh);
    const px = (s) => ml + (Math.log10(Math.max(s, 1)) / Math.log10(T_MAX)) * (W - ml - mr);
    const [lo, hi] = { scaled: [-5, 0.5], gap: [-9, 0], tracking: [0, 2] }[kind];
    const py = kind === "tracking"
      ? (y) => mt + ((hi - clamp(y, lo, hi)) / (hi - lo)) * (Hh - mt - mb)
      : (h) => mt + ((hi - clamp(Math.log10(h), lo, hi)) / (hi - lo)) * (Hh - mt - mb);
    ctx.strokeStyle = "rgba(136,136,136,0.35)"; ctx.fillStyle = fg(); ctx.lineWidth = 1;
    const ticks = kind === "tracking" ? [0, 0.5, 1, 1.5, 2] : Array.from({ length: Math.floor(hi) - lo + 1 }, (_, k) => lo + k);
    for (const e of ticks) {
      const y = py(kind === "tracking" ? e : 10 ** e);
      if (kind !== "gap" || e % 2 === 0) {
        ctx.beginPath(); ctx.moveTo(ml, y); ctx.lineTo(W - mr, y); ctx.stroke();
        mathText(ctx, kind === "tracking" ? `$${e}$` : decade(e), ml - 5, y + 4, { align: "right" });
      }
    }
    mathText(ctx, { scaled: "$h_t\\,t^{p/(p-1)}$", gap: "$h_t$", tracking: "$y_t$" }[kind], ml + 6, mt + 13);
    for (let e = 0; e <= 5; e++) {
      ctx.beginPath(); ctx.moveTo(px(10 ** e), mt); ctx.lineTo(px(10 ** e), Hh - mb); ctx.stroke();
      mathText(ctx, decade(e), px(10 ** e), Hh - mb + 14, { align: "center" });
    }
    mathText(ctx, "$t$", W - mr - 2, Hh - 2, { align: "right" });
    const value = { scaled: (R, s) => R.H[s] * s ** K.beta, gap: (R, s) => R.H[s], tracking: (R, s) => R.Y[s] }[kind];
    const series = (f, n) => {
      ctx.beginPath();
      let on = false;
      for (const s of TIMES) {
        if (s > n) break;
        const v = f(s);
        if (!Number.isFinite(v)) { on = false; continue; }
        (on ? ctx.lineTo : ctx.moveTo).call(ctx, px(s), py(v)); on = true;
      }
      ctx.stroke();
    };
    const formula = p >= 3 ? "Thm. 4" : "formula of Thm. 4";
    const dashed = (f, label, at, dy) => {
      ctx.setLineDash([5, 4]); ctx.strokeStyle = fg(); ctx.globalAlpha = 0.6; series(f, T_MAX);
      ctx.setLineDash([]); ctx.globalAlpha = 1; mathText(ctx, label, px(at), py(f(at)) + dy);
    };
    if (kind === "gap") { // the slow starts for all exponents, between the rates 1/t and 1/t²
      ctx.setLineDash([1, 4]); ctx.strokeStyle = fg(); ctx.globalAlpha = 0.6;
      series((s) => S.u0 ** 2 / s, T_MAX); series((s) => S.u0 ** 2 / s ** 2, T_MAX);
      ctx.setLineDash([]); ctx.globalAlpha = 1;
      mathText(ctx, "$1/t$", px(2), py(S.u0 ** 2 / 2) + 15);
      mathText(ctx, "$1/t^2$", px(30), py(S.u0 ** 2 / 900) + 15);
      ctx.strokeStyle = GRAY; ctx.lineWidth = 1;
      EXPONENTS.filter((e) => e !== p).forEach((e, i) => {
        const at = i % 2 ? 4000 : 30000; // stagger the labels
        series((s) => fans[S.u0][e].H[s], t);
        if (t >= at) mathText(ctx, `$p = ${e}$`, px(at) + 4, py(fans[S.u0][e].H[at]) - 6, { align: "right" });
      });
      dashed((s) => K.limit * s ** -K.beta, formula, 300, -8);
    } else if (kind === "scaled") dashed(() => K.limit, formula, 1.3, -6);
    else dashed(() => K.C, "$C_p$ (Prop. 13)", 1500, -6);
    ctx.lineWidth = 1.6;
    ctx.strokeStyle = TEAL; series((s) => value(S.user, s), t);
    ctx.strokeStyle = RED; series((s) => value(S.slow, s), t);
    const legend = [[RED, `slow start, $p = ${p}$`], [TEAL, "from your $x_0$"]];
    if (kind === "gap") legend.push([GRAY, "slow starts, other $p$"]);
    const lx = kind === "scaled" ? ml + 6 : W - mr - 132; // where the chart is empty
    let y = kind === "scaled" ? Hh - mb - 22 : mt + 14;
    for (const [color, name] of legend) {
      ctx.fillStyle = color; ctx.fillRect(lx, y - 8, 10, 10);
      ctx.fillStyle = fg(); mathText(ctx, name, lx + 14, y + 1); y += 15;
    }
  }

  function draw() {
    drawGeometry(); drawChart();
    const { K } = S, tracking = get("chart", "scaled", Object.keys(CHARTS)) === "tracking";
    slots.t.textContent = t;
    for (const [slot, R] of [[slots.slow, S.slow], [slots.user, S.user]]) {
      if (tracking) showNumber(slot, R.Y[t], 4); else showNumber(slot, R.H[t] * t ** K.beta, 3);
    }
  }

  function loop() {
    if (playing && t < T_MAX) { t = Math.min(T_MAX, t + Math.max(1, Math.round(t * 0.04))); draw(); }
    raf = requestAnimationFrame(loop);
  }
  play.addEventListener("click", () => { playing = !playing; play.textContent = playing ? "pause" : "play"; if (playing && t >= T_MAX) t = 1; });
  restart.addEventListener("click", () => { t = 1; playing = true; play.textContent = "pause"; draw(); });
  let dragging = false;
  const moveTo = (ev) => {
    const r = geo.getBoundingClientRect(), z = zoom();
    const u = z.c[0] - z.h + ((ev.clientX - r.left) / r.width) * 2 * z.h;
    const w = z.c[1] + z.h - ((ev.clientY - r.top) / r.height) * 2 * z.h;
    model.set("ux", Math.round(u * 1e4) / 1e4);
    model.set("uy", Math.round(w * 1e4) / 1e4);
  };
  geo.addEventListener("pointerdown", (ev) => { dragging = true; geo.setPointerCapture(ev.pointerId); moveTo(ev); });
  geo.addEventListener("pointermove", (ev) => { if (dragging) moveTo(ev); });
  geo.addEventListener("pointerup", () => { dragging = false; });
  for (const key of ["p", "u0", "ux", "uy"]) model.on(`change:${key}`, start);
  for (const key of ["chart", "zoom"]) model.on(`change:${key}`, () => { const keep = t; start(); t = keep; draw(); });
  start();
  loop();
  return () => cancelAnimationFrame(raf);
}

export default { render };
