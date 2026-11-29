// Theorem 6 in the plane: Frank–Wolfe with exact line search on the unit disk for
// f(x) = ‖x − p‖² with p = (0, 1). For a horizon T the starting point is built as in the proof:
// run the backward dynamics G from (ε, 1 − 4ε/3 + 2ε²) with ε = 1/(11 + 3T) until the residual
// exceeds 1/10, and realize the last pair below the threshold by a point of the disk (Lemma 9).
// From there the primal gap h_t = r_t² stays between 9/(54 + 8t)² (Theorem 6) and 1/(t + 1/r₀)²
// (Proposition 3) for all t ≤ T. The chart shows t²·h_t on log–log axes: a level curve is the rate
// 1/t², a falling one is faster. Forward, a rounding error roughly doubles at every step, so the
// run is computed in fixed-point arithmetic on BigInt with a chosen number of bits; with 64-bit
// floats it leaves the slow trajectory after about 40 steps. Everything runs in the browser and
// uses only model.get/set/on (no kernel). An illustration, not part of the formal check.

export const T_MAX = 4000;
export const HORIZONS = [50, 100, 200, 500, 1000];
export const PRECISIONS = [0, 128, 256, 512, 1024, 2048]; // 0: 64-bit floats

// --- arithmetic: 64-bit floats, or fixed point with `bits` fractional bits on BigInt ---

export const FLOAT = {
  of: (n, d = 1) => n / d, add: (a, b) => a + b, sub: (a, b) => a - b, mul: (a, b) => a * b,
  div: (a, b) => a / b, sqrt: (a) => Math.sqrt(Math.max(a, 0)), sign: (a) => Math.sign(a),
  num: (a) => a,
};

function isqrt(n) {
  if (n < 2n) return n;
  const len = n.toString(16).length * 4, cut = Math.max(0, len - 100) & ~1;
  // start above the root, from the leading 100 bits, and descend by Newton's iteration
  let x = (BigInt(Math.ceil(Math.sqrt(Number(n >> BigInt(cut))))) + 2n) << BigInt(cut / 2);
  for (;;) { const y = (x + n / x) >> 1n; if (y >= x) return x; x = y; }
}

export function fixed(bits) {
  const B = BigInt(bits);
  return {
    of: (n, d = 1) => (BigInt(n) << B) / BigInt(d), add: (a, b) => a + b, sub: (a, b) => a - b,
    mul: (a, b) => (a * b) >> B, div: (a, b) => (a << B) / b,
    sqrt: (a) => (a <= 0n ? 0n : isqrt(a << B)), sign: (a) => (a > 0n ? 1 : a < 0n ? -1 : 0),
    num: (a) => {
      const m = a < 0n ? -a : a, shift = Math.max(0, m.toString(16).length * 4 - 64);
      const v = Number(m >> BigInt(shift)) * 2 ** (shift - bits);
      return a < 0n ? -v : v;
    },
  };
}

export const field = (bits) => (bits ? fixed(bits) : FLOAT);

// --- the construction of Theorem 6 ---

// The backward iterates (u_k, v_k) = G^k(ε, 1 − 4ε/3 + 2ε²), up to the first u_N > 1/10.
export function backward(T, K = FLOAT) {
  const one = K.of(1), tenth = K.of(1, 10), eps = K.of(1, 11 + 3 * T);
  let r = eps, s = K.add(K.sub(one, K.mul(K.of(4, 3), eps)), K.mul(K.of(2), K.mul(eps, eps)));
  const u = [r], v = [s];
  while (K.sign(K.sub(r, tenth)) <= 0) {
    const s2 = K.mul(s, s), a = K.add(one, r);
    const X = K.sub(K.mul(a, s2), r);
    const Y = K.sqrt(K.mul(K.sub(one, s2), K.sub(one, K.mul(K.mul(a, a), s2))));
    s = K.add(X, Y); r = K.div(r, s);
    u.push(r); v.push(s);
  }
  return { u, v };
}

// Lemma 9: a point x of the disk with ‖x − p‖ = r whose next residual is s·r.
export function realize(r, s, K = FLOAT) {
  const one = K.of(1), s2 = K.mul(s, s), a = K.add(one, r), q = K.mul(a, s2);
  const root = K.sqrt(K.mul(K.sub(one, s2), K.sub(one, K.mul(a, q))));
  const theta = K.sub(K.sub(K.of(0), q), root);
  return [K.mul(r, K.sqrt(K.sub(one, K.mul(theta, theta)))), K.add(one, K.mul(r, theta))];
}

// The coefficient c in s = 1 − 4r/3 + c r² (Lemma 15 keeps it in [1, 5/2] on the slow trajectory).
const coefficient = (r, s, K) =>
  K.num(K.div(K.add(K.sub(s, K.of(1)), K.mul(K.of(4, 3), r)), K.mul(r, r)));

// Frank–Wolfe with exact line search from x: residuals, coefficients and iterates as floats.
export function run(x, steps = T_MAX, K = FLOAT) {
  const zero = K.of(0), one = K.of(1), R = [], C = [], pts = [];
  let prev = null;
  for (let t = 0; t <= steps; t++) {
    const w = [K.sub(zero, x[0]), K.sub(one, x[1])]; // p − x
    const r = K.sqrt(K.add(K.mul(w[0], w[0]), K.mul(w[1], w[1])));
    R.push(K.num(r)); pts.push([K.num(x[0]), K.num(x[1])]);
    if (K.sign(r) <= 0) break;
    if (prev !== null) C.push(coefficient(prev, K.div(r, prev), K));
    const v = [K.div(w[0], r), K.div(w[1], r)]; // the oracle's answer
    const d = [K.sub(v[0], x[0]), K.sub(v[1], x[1])];
    const dd = K.add(K.mul(d[0], d[0]), K.mul(d[1], d[1]));
    if (K.sign(dd) <= 0) break;
    let g = K.div(K.add(K.mul(w[0], d[0]), K.mul(w[1], d[1])), dd); // the exact step
    if (K.sign(g) < 0) g = zero;
    if (K.sign(K.sub(g, one)) > 0) g = one;
    x = [K.add(x[0], K.mul(g, d[0])), K.add(x[1], K.mul(g, d[1]))];
    prev = r;
  }
  return { R, C, pts };
}

// The instance for a horizon T: the exact slow trajectory (from the backward iterates, which are
// numerically stable) and the run computed forward from the start with `bits` of precision.
export function instance(T, bits, steps = T_MAX) {
  const exact = backward(T), K0 = exact.u.length - 2;
  const R = [], C = [];
  for (let k = K0; k >= 0; k--) { R.push(exact.u[k]); C.push(coefficient(exact.u[k], exact.v[k], FLOAT)); }
  R.push(exact.u[0] * exact.v[0]);
  const K = field(bits), b = bits ? backward(T, K) : exact;
  const computed = run(realize(b.u[K0], b.v[K0], K), steps, K);
  const leaves = computed.C.findIndex((c) => !(c >= 1 && c <= 2.5));
  return { T, bits, K: K0, r0: exact.u[K0], exact: { R, C }, computed,
    leaves: leaves < 0 ? computed.C.length : leaves };
}

export const lower = (t) => 9 / (54 + 8 * t) ** 2; // Theorem 6
export const upper = (r0, t) => (r0 / (1 + t * r0)) ** 2; // Proposition 3; at most 1/t²

// --- drawing ---

const RED = "#d1495b", TEAL = "#2a9d8f", GRAY = "rgba(136,136,136,0.55)";
const ZOOMS = { disk: { name: "disk", c: [0, 0], h: 1.2 }, near: { name: "near p", c: [0, 0.93], h: 0.13 } };
const arithmetic = (bits) => (bits ? `${bits}-bit arithmetic` : "64-bit floats");
const clamp = (v, a, b) => Math.min(b, Math.max(a, v));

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
  const box = el("div", "lemmata-lb");
  const controls = el("div", "lb-controls");
  const btns = {};
  const group = (label, key, options) => {
    const g = el("div", "lb-group"); g.append(el("span", "lb-label", label));
    for (const [value, name] of options) {
      const b = el("button", "lb-btn", name); b.type = "button";
      b.addEventListener("click", () => model.set(key, value));
      g.append(b); btns[`${key}:${value}`] = b;
    }
    controls.append(g); return g;
  };
  group("Horizon T", "horizon", HORIZONS.map((T) => [T, String(T)]));
  group("Arithmetic", "bits", PRECISIONS.map((b) => [b, b ? `${b} bits` : "64-bit floats"]));
  group("Chart", "chart", [["gap", "primal gap"], ["band", "stable band"]]);
  const gView = group("View", "zoom", Object.entries(ZOOMS).map(([k, z]) => [k, z.name]));
  const play = el("button", "lb-btn", "pause"); play.type = "button";
  const restart = el("button", "lb-btn", "restart"); restart.type = "button";
  gView.append(play, restart);
  const panes = el("div", "lb-panes");
  const geo = el("canvas", "lb-geo"), chart = el("canvas", "lb-chart");
  panes.append(geo, chart);
  const stats = el("p", "lb-stats"), verdict = el("p", "lb-verdict");
  box.append(controls, panes, stats, verdict);
  root.append(box);
  const gctx = setupCanvas(geo, 300, 300), cctx = setupCanvas(chart, 370, 300);
  let I = null, user = null, t = 1, playing = true, raf = null;
  const fg = () => getComputedStyle(root).color || "#333";
  const get = (key, fallback, allowed) => {
    const v = model.get(key);
    return (allowed ? allowed.includes(v) : typeof v === "number" && Number.isFinite(v)) ? v : fallback;
  };
  const zoom = () => ZOOMS[get("zoom", "near", Object.keys(ZOOMS))];
  const X = (u) => { const z = zoom(); return ((u - z.c[0] + z.h) / (2 * z.h)) * 300; };
  const Y = (w) => { const z = zoom(); return ((z.c[1] + z.h - w) / (2 * z.h)) * 300; };

  function start() {
    const T = get("horizon", 200, HORIZONS), bits = get("bits", 256, PRECISIONS);
    if (!I || I.T !== T || I.bits !== bits) I = instance(T, bits);
    let x0 = [get("ux", 0.55), get("uy", -0.35)];
    const n = Math.hypot(x0[0], x0[1]);
    if (n > 0.995) x0 = [(x0[0] / n) * 0.995, (x0[1] / n) * 0.995];
    user = run(x0);
    const state = { horizon: T, bits, chart: get("chart", "gap", ["gap", "band"]), zoom: get("zoom", "near", Object.keys(ZOOMS)) };
    for (const [key, b] of Object.entries(btns)) {
      const [k, value] = key.split(":");
      b.setAttribute("aria-pressed", String(state[k]) === value ? "true" : "false");
    }
    const { leaves, K } = I;
    verdict.textContent = leaves > T
      ? `With ${arithmetic(bits)} the computed run (red) follows the constructed trajectory through the horizon T = ${T}: ` +
        "for t ≤ T the primal gap h_t stays above 9/(54 + 8t)² (Theorem 6) and below 1/t² (Proposition 3), so t²·h_t stays level. " +
        `It leaves the slow trajectory at t = ${leaves}, ` +
        (leaves > K ? `after the ${K} constructed steps.` : "when the rounding error has grown to order one.")
      : `With ${arithmetic(bits)} the rounding error roughly doubles at every step, and the computed run (red) falls off the ` +
        `slow trajectory at t = ${leaves}, before the horizon T = ${T}. The exact run (gray) stays slow: Theorem 6 is about ` +
        "exact arithmetic, and its starting point has to be known to about T bits.";
    t = 1;
    draw();
  }

  function path(ctx, pts, n) {
    ctx.beginPath();
    for (let i = 0; i <= n; i++) (i ? ctx.lineTo : ctx.moveTo).call(ctx, X(pts[i][0]), Y(pts[i][1]));
    ctx.stroke();
  }

  function drawGeometry() {
    const ctx = gctx, z = zoom();
    ctx.clearRect(0, 0, 300, 300);
    ctx.beginPath(); ctx.arc(X(0), Y(0), 300 / (2 * z.h), 0, 2 * Math.PI);
    ctx.fillStyle = "rgba(136,136,136,0.16)"; ctx.fill();
    ctx.strokeStyle = "rgba(136,136,136,0.8)"; ctx.lineWidth = 1.2; ctx.stroke();
    for (const [R, color] of [[user, TEAL], [I.computed, RED]]) {
      const n = Math.min(t, R.pts.length - 1), x = R.pts[n], r = Math.hypot(x[0], 1 - x[1]);
      ctx.strokeStyle = color; ctx.fillStyle = color; ctx.lineWidth = 1; ctx.globalAlpha = 0.8;
      path(ctx, R.pts, n);
      if (r > 0) { // toward the oracle's answer v = (p − x)/‖p − x‖
        ctx.setLineDash([3, 3]); ctx.globalAlpha = 0.45; ctx.beginPath(); ctx.moveTo(X(x[0]), Y(x[1]));
        ctx.lineTo(X(-x[0] / r), Y((1 - x[1]) / r)); ctx.stroke(); ctx.setLineDash([]);
      }
      ctx.globalAlpha = 1;
      ctx.beginPath(); ctx.arc(X(x[0]), Y(x[1]), 3.2, 0, 2 * Math.PI); ctx.fill();
    }
    ctx.strokeStyle = fg(); ctx.fillStyle = fg(); ctx.lineWidth = 1.5; ctx.font = "12px sans-serif";
    const u = user.pts[0];
    ctx.beginPath(); ctx.moveTo(X(u[0]) - 5, Y(u[1]) - 5); ctx.lineTo(X(u[0]) + 5, Y(u[1]) + 5);
    ctx.moveTo(X(u[0]) - 5, Y(u[1]) + 5); ctx.lineTo(X(u[0]) + 5, Y(u[1]) - 5); ctx.stroke();
    ctx.fillText("x₀", X(u[0]) + 7, Y(u[1]) - 6);
    ctx.beginPath(); ctx.arc(X(0), Y(1), 3.5, 0, 2 * Math.PI); ctx.fill();
    ctx.fillText("p", X(0) + 7, Y(1) - 6);
  }

  function drawChart() {
    const ctx = cctx, W = 370, Hh = 300, ml = 44, mr = 8, mt = 10, mb = 30;
    const band = get("chart", "gap", ["gap", "band"]) === "band", T = I.T;
    ctx.clearRect(0, 0, W, Hh);
    const px = (s) => ml + (Math.log10(Math.max(s, 1)) / Math.log10(T_MAX)) * (W - ml - mr);
    const ly0 = -6, ly1 = 0.6, c0 = 0, c1 = 3.5;
    const py = band
      ? (c) => mt + ((c1 - clamp(c, c0, c1)) / (c1 - c0)) * (Hh - mt - mb)
      : (h) => mt + ((ly1 - Math.log10(Math.max(h, 10 ** ly0))) / (ly1 - ly0)) * (Hh - mt - mb);
    ctx.strokeStyle = "rgba(136,136,136,0.35)"; ctx.fillStyle = fg(); ctx.font = "11px sans-serif"; ctx.lineWidth = 1;
    if (band) {
      ctx.fillStyle = "rgba(136,136,136,0.18)"; ctx.fillRect(ml, py(2.5), W - ml - mr, py(1) - py(2.5));
      ctx.fillStyle = fg();
      for (const c of [0, 1, 2, 2.5, 3]) {
        ctx.beginPath(); ctx.moveTo(ml, py(c)); ctx.lineTo(W - mr, py(c)); ctx.stroke();
        ctx.fillText(String(c), 22, py(c) + 4);
      }
      ctx.fillText("c", 4, mt + 10);
      ctx.fillText("Lemma 15: 1 ≤ c ≤ 5/2", ml + 6, py(1) - 6);
    } else {
      for (let e = ly0; e <= 0; e++) {
        ctx.beginPath(); ctx.moveTo(ml, py(10 ** e)); ctx.lineTo(W - mr, py(10 ** e)); ctx.stroke();
        ctx.fillText(e ? "1e" + e : "1", 4, py(10 ** e) + 4);
      }
      ctx.fillText("t²·h", 4, mt + 6);
    }
    for (const s of [1, 10, 100, 1000]) {
      ctx.beginPath(); ctx.moveTo(px(s), mt); ctx.lineTo(px(s), Hh - mb); ctx.stroke();
      ctx.fillText(String(s), px(s) - 6, Hh - mb + 14);
    }
    ctx.fillText("t", W - mr - 8, Hh - 4);
    ctx.strokeStyle = fg(); ctx.globalAlpha = 0.5;
    ctx.beginPath(); ctx.moveTo(px(T), mt); ctx.lineTo(px(T), Hh - mb); ctx.stroke();
    ctx.globalAlpha = 1; ctx.fillText("T", px(T) + 3, mt + 10);
    const curve = (f, from, to) => {
      ctx.beginPath();
      for (let k = 0; k <= 120; k++) {
        const s = from * (to / from) ** (k / 120);
        (k ? ctx.lineTo : ctx.moveTo).call(ctx, px(s), py(f(s)));
      }
      ctx.stroke();
    };
    const series = (values, n) => { // values[i] belongs to time i; the band chart stops at the exit
      ctx.beginPath();
      for (let i = 1; i <= Math.min(n, values.length - 1); i++) {
        (i > 1 ? ctx.lineTo : ctx.moveTo).call(ctx, px(i), py(values[i]));
        if (band && !(values[i] >= c0 && values[i] <= c1)) break;
      }
      ctx.stroke();
    };
    if (!band) { // the bounds, times t²: Proposition 3 gives h_t ≤ 1/t² from every start
      const low = (s) => s * s * lower(s);
      ctx.setLineDash([5, 4]); ctx.strokeStyle = fg(); ctx.globalAlpha = 0.6;
      curve(() => 1, 1, T_MAX); curve(low, 1, T);
      ctx.setLineDash([1, 4]); curve(low, T, T_MAX);
      ctx.setLineDash([]); ctx.globalAlpha = 1;
      ctx.fillText("Prop. 3", px(1.3), py(1) - 5);
      ctx.fillText("Thm. 6", px(22), py(low(22)) + 16);
    }
    const key = band ? "C" : "R", val = band ? (a) => a : (a) => a.map((r, i) => i * i * r * r);
    ctx.strokeStyle = GRAY; ctx.lineWidth = 5; series(val(I.exact[key]), T_MAX);
    ctx.lineWidth = 1.6;
    if (!band) { ctx.strokeStyle = TEAL; series(val(user.R), t); }
    ctx.strokeStyle = RED; series(val(I.computed[key]), t);
    let y = Hh - mb - (band ? 22 : 36);
    const legend = [[GRAY, "exact, from the construction"], [RED, `computed, ${arithmetic(I.bits)}`]];
    if (!band) legend.push([TEAL, "from your x₀, 64-bit floats"]);
    for (const [color, name] of legend) {
      ctx.fillStyle = color; ctx.fillRect(ml + 6, y - 8, 10, 10);
      ctx.fillStyle = fg(); ctx.fillText(name, ml + 20, y + 1); y += 14;
    }
  }

  function draw() {
    drawGeometry(); drawChart();
    const n = Math.min(t, I.computed.R.length - 1), e = Math.min(n, I.exact.R.length - 1);
    const scaled = (h) => (n * n * h).toPrecision(2);
    stats.textContent = `t = ${n}   r₀ = ${I.r0.toFixed(4)}   slow steps K = ${I.K}   t²·h_t: computed ` +
      `${scaled(I.computed.R[n] ** 2)} · exact ${n === e ? scaled(I.exact.R[e] ** 2) : "—"} · ` +
      `Thm. 6 ${n <= I.T ? "≥ " + scaled(lower(n)) : "—"}`;
  }

  function loop() {
    if (playing && t < T_MAX) { t = Math.min(T_MAX, t + Math.max(1, Math.round(t * 0.03))); draw(); }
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
  for (const key of ["horizon", "bits", "ux", "uy"]) model.on(`change:${key}`, start);
  for (const key of ["chart", "zoom"]) model.on(`change:${key}`, () => { const keep = t; start(); t = keep; draw(); });
  start();
  loop();
  return () => cancelAnimationFrame(raf);
}

export default { render };
