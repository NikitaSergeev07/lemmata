// Browser illustrations only; never used as evidence by the Lean checker.
// Rounded algebraic parameters: arXiv:2610.15125v1, Appendices F and G.
const presets = {
  10: { q: 0.5644232779728935, chi: [1.453201112965716], sigmaWeights: [1] },
  100: { q: 0.8598997780525484, chi: [1.8475859237053423, 1.8333370638885737],
    sigmaWeights: [0.4328937893748216, 1 - 0.4328937893748216] },
};
const clamp = (x, a, b) => Math.min(b, Math.max(a, x));
const colors = ["var(--nag-blue)", "var(--nag-orange)"];
const decimal = (x) => x.toFixed(7);
const short = (x) => x.toPrecision(5);

export function example(kappa) {
  const { q, chi, sigmaWeights } = presets[kappa];
  const alpha = 1 - 1 / Math.sqrt(kappa);
  // The paper's weights at 100 normalize sigma, not iterate distance.
  // Multiply each by |p_s(z)|² and renormalize; the common factors cancel.
  const raw = chi.map((x, j) => sigmaWeights[j] / (q + alpha ** 2 - alpha * x) ** 2);
  const total = raw.reduce((a, b) => a + b, 0);
  const theta = chi.map((x) => Math.acos(clamp(x / (2 * Math.sqrt(q)), -1, 1)));
  return { q, alpha, theta, weights: raw.map((w) => w / total) };
}

// x_(n+1), normalized by ||x_1||, after a constant rotation of each plane.
export function tailPoint(spec, j, n, rescaled = false) {
  const r = Math.sqrt(spec.weights[j]) * (rescaled ? 1 : spec.q ** (n / 2));
  const a = n * spec.theta[j];
  return [r * Math.cos(a), r * Math.sin(a)];
}

export function tiltState(weight, step, sameCircle) {
  const { q, alpha } = example(10);
  const low = sameCircle ? q : alpha ** 2;
  const remaining = (1 - weight) * (low / q) ** step;
  const highWeight = weight / (remaining + weight);
  const mean = low + highWeight * (q - low);
  const variance = highWeight * (1 - highWeight) * (q - low) ** 2;
  const nextWeight = highWeight * q / mean;
  return { low, high: q, highWeight, mean, variance, nextWeight,
    nextMean: low + nextWeight * (q - low) };
}

function h(tag, cls, text) {
  const element = document.createElement(tag);
  if (cls) element.className = cls;
  if (text != null) element.textContent = text;
  return element;
}

function svg(tag, attrs, text) {
  const element = document.createElementNS("http://www.w3.org/2000/svg", tag);
  for (const [key, val] of Object.entries(attrs)) element.setAttribute(key, val);
  if (text != null) element.textContent = text;
  return element;
}

function chart(viewBox, label) {
  const plot = svg("svg", { viewBox, role: "img", "aria-label": label });
  plot.append(svg("title", {}, label));
  return plot;
}

function control(type, label) {
  const input = h(type === "select" ? "select" : "input");
  if (type !== "select") input.type = type;
  const title = h("span", "nag-control-label", label);
  const row = h("label", `nag-control nag-control-${type}`);
  row.append(title, input);
  return { input, title, row };
}

function select(label, entries) {
  const out = control("select", label);
  for (const [value, title] of entries) {
    const option = h("option", "", title);
    option.value = value;
    out.input.append(option);
  }
  return out;
}

function range(label, min, max) {
  const out = control("range", label);
  out.input.min = min;
  out.input.max = max;
  out.input.step = 1;
  return out;
}

function num(model, key, fallback, min, max) {
  const value = Number(model.get(key) ?? fallback);
  return clamp(Math.round(Number.isFinite(value) ? value : fallback), min, max);
}

function readout(label, value) {
  const box = h("div", "nag-value");
  box.append(h("span", "", label), h("strong", "", value));
  return box;
}

function axes(plot, x, y, half) {
  plot.append(svg("path", { d: `M ${x - half} ${y} h ${2 * half} M ${x} ${y - half} v ${2 * half}`,
    class: "nag-axis" }));
}

function tailPanel(spec, j, step, rescaled) {
  const color = colors[j];
  const plot = chart("0 0 264 236", `Plane ${j + 1}, ${rescaled ? "contraction removed" : "actual scale"}`);
  const centerX = 132, centerY = 118, scale = 97;
  axes(plot, centerX, centerY, 104);
  const radius = scale * Math.sqrt(spec.weights[j]);
  plot.append(svg("circle", { cx: centerX, cy: centerY, r: radius, class: "nag-guide", stroke: color }));
  const pts = Array.from({ length: step + 1 }, (_, t) => {
    const [a, b] = tailPoint(spec, j, t, rescaled);
    return [centerX + scale * a, centerY - scale * b];
  });
  const [x, y] = pts.at(-1);
  plot.append(svg("polyline", { points: pts.map((p) => p.join(",")).join(" "),
    stroke: color, class: "nag-trail" }));
  plot.append(svg("circle", { cx: pts[0][0], cy: pts[0][1], r: 4, class: "nag-start", stroke: color }));
  plot.append(svg("circle", { cx: x, cy: y, r: 5, class: "nag-point", fill: color }));
  const figure = h("figure", "nag-plot");
  figure.append(plot, h("figcaption", "", `Plane ${j + 1} · θ = ${spec.theta[j].toFixed(4)} rad · ` +
    `${(100 * spec.weights[j]).toFixed(1)}% of squared tail norm`));
  return figure;
}

function spiralWidget(model, body, watch) {
  const which = select("Condition number κ", [[10, "10 · 1 spiral"], [100, "100 · 2 spirals"]]);
  const step = range("Tail step n", 0, 90);
  const scale = control("checkbox", "Remove contraction");
  which.input.addEventListener("change", () => model.set("kappa", Number(which.input.value)));
  step.input.addEventListener("input", () => model.set("step", Number(step.input.value)));
  scale.input.addEventListener("change", () => model.set("rescaled", scale.input.checked));
  const controls = h("div", "nag-controls");
  controls.append(which.row, step.row, scale.row);
  const plots = h("div", "nag-plots");
  const data = h("div", "nag-values");
  const status = h("p", "nag-status");
  status.setAttribute("aria-live", "polite");
  body.append(controls, plots, data, status, h("p", "nag-foot",
    "The open marker is x₁ and the filled marker is xₙ₊₁. Both planes use the same scale. " +
    "Rotations and the initial scale are chosen for display; the cold-start prefix is not drawn. " +
    "The paper certifies these examples separately. This widget evaluates rounded data, not Lean proofs."));
  function draw() {
    const kappa = Number(model.get("kappa")) === 100 ? 100 : 10;
    const n = num(model, "step", 26, 0, 90);
    const rescaled = model.get("rescaled") === true;
    const spec = example(kappa);
    which.input.value = String(kappa);
    step.input.value = String(n);
    step.title.textContent = `Tail step n: ${n}`;
    scale.input.checked = rescaled;
    plots.replaceChildren(...spec.theta.map((_, j) => tailPanel(spec, j, n, rescaled)));
    data.replaceChildren(readout("Worst-case factor", decimal(spec.q)),
      readout("Quadratic factor", decimal(spec.alpha ** 2)),
      readout("True squared tail ratio qⁿ", short(spec.q ** n)));
    status.textContent = `κ = ${kappa}, tail step ${n}. ` +
      (kappa === 100 ? "Two orthogonal planes: the tail has four real dimensions. " : "One planar spiral. ") +
      (rescaled ? "Only the rotation is shown; the ratio above keeps the original scale." :
        "Each step contracts lengths by √q and rotates each plane by its own angle.");
  }
  watch(["kappa", "step", "rescaled"], draw);
}

function diskPanel(spec, state, sameCircle) {
  const plot = chart("0 0 280 254", "Two atoms in the feasible disk; circles indicate their radii");
  const x = 140, y = 127, r = 103, w = r / Math.sqrt(spec.alpha);
  axes(plot, x, y, 109);
  plot.append(svg("circle", { cx: x, cy: y, r, class: "nag-disc" }));
  for (const [i, rate] of [state.low, state.high].entries()) {
    if (!(sameCircle && i === 0))
      plot.append(svg("circle", { cx: x, cy: y, r: w * Math.sqrt(rate),
        class: "nag-guide", stroke: colors[i] }));
    const a = i === 1 ? spec.theta[0] : sameCircle ? -spec.theta[0] : 0;
    const px = x + w * Math.sqrt(rate) * Math.cos(a);
    const py = y - w * Math.sqrt(rate) * Math.sin(a);
    const mass = i === 1 ? state.highWeight : 1 - state.highWeight;
    plot.append(svg("circle", { cx: px, cy: py, r: 3 + 14 * Math.sqrt(mass), fill: colors[i],
      class: "nag-atom", "fill-opacity": mass ? 0.85 : 0.25 }));
  }
  const figure = h("figure", "nag-plot");
  figure.append(plot, h("figcaption", "", sameCircle ? "Two conjugate atoms on one circle" :
    "A quadratic atom and an optimal rotating atom (κ = 10)"));
  return figure;
}

function massBar(label, high) {
  const row = h("div", "nag-mass-row");
  const bar = h("div", "nag-mass");
  const a = h("span", "nag-mass-low"), b = h("span", "nag-mass-high");
  a.style.width = `${100 * clamp(1 - high, 0, 1)}%`;
  b.style.width = `${100 * clamp(high, 0, 1)}%`;
  bar.setAttribute("aria-hidden", "true");
  bar.append(a, b);
  row.append(h("strong", "", label), bar,
    h("span", "", `${(100 * (1 - high)).toFixed(1)}% blue · ${(100 * high).toFixed(1)}% orange`));
  return row;
}

function tiltWidget(model, body, watch) {
  const mode = select("Atoms", [["mixed", "Different radii"], ["same", "Same radius"]]);
  const weight = range("Initial orange mass", 0, 100);
  const step = range("Reweightings", 0, 24);
  const next = h("button", "nag-button", "Reweight once");
  next.type = "button";
  next.addEventListener("click", () => model.set("step", Math.min(24, num(model, "step", 0, 0, 24) + 1)));
  mode.input.addEventListener("change", () => model.set("sameCircle", mode.input.value === "same"));
  weight.input.addEventListener("input", () => model.set("mass", Number(weight.input.value)));
  step.input.addEventListener("input", () => model.set("step", Number(step.input.value)));
  const controls = h("div", "nag-controls");
  controls.append(mode.row, weight.row, step.row, next);
  const plotBox = h("div", "nag-tilt-plot"), bars = h("div", "nag-mass-rows");
  const grid = h("div", "nag-tilt-grid");
  const data = h("div", "nag-values");
  const status = h("p", "nag-status");
  status.setAttribute("aria-live", "polite");
  grid.append(plotBox, bars);
  body.append(controls, grid, data, status, h("p", "nag-foot",
    "Multiply each mass by its squared radius and divide by the current mean. The outer disk is fixed. " +
    "Shown with rounded radii; the mean is the disk objective, not an asymptotic rate for a mixed trajectory."));
  function draw() {
    const same = model.get("sameCircle") === true;
    const n = num(model, "step", 0, 0, 24), initial = num(model, "mass", 30, 0, 100);
    const spec = example(10), state = tiltState(initial / 100, n, same);
    mode.input.value = same ? "same" : "mixed";
    step.input.value = String(n);
    weight.input.value = String(initial);
    next.disabled = n >= 24;
    weight.title.textContent = `Initial orange mass: ${initial}%`;
    step.title.textContent = `Reweightings: ${n}`;
    plotBox.replaceChildren(diskPanel(spec, state, same));
    bars.replaceChildren(massBar("Current mass", state.highWeight), massBar("After one more", state.nextWeight));
    data.replaceChildren(readout("Current mean J", decimal(state.mean)),
      readout("Next mean J′", decimal(state.nextMean)),
      readout("Gain · variance / J", short(state.variance / state.mean)));
    status.textContent = same ? "Same radius: no mass changes and the objective stays fixed." :
      (initial === 0 || initial === 100 ? "A single occupied radius: reweighting leaves the measure unchanged." :
        "Both radii carry mass. The outer atom gains weight and the objective improves.");
  }
  watch(["sameCircle", "step", "mass"], draw);
}

function render({ model, el }) {
  const tilt = model.get("demo") === "tilt";
  const body = h("section", "nag-widget");
  body.setAttribute("aria-label", tilt ? "Disk reweighting" : "Nesterov spiral examples");
  body.append(h("p", "nag-kicker", tilt ? "Proposition 3.2 · illustration" : "Paper examples · illustration"),
    h("h3", "nag-title", tilt ? "Why concentrate on one circle?" : "One spiral or two?"));
  el.append(body);
  let disposed = false;
  const watch = (keys, draw) => {
    keys.forEach((key) => model.on(`change:${key}`, () => { if (!disposed) draw(); }));
    draw();
  };
  (tilt ? tiltWidget : spiralWidget)(model, body, watch);
  return () => { disposed = true; body.remove(); };
}

export default { render };
