import assert from "node:assert/strict";
import {test} from "node:test";
import {HORIZONS, PRECISIONS, backward, fixed, instance, lower, run, upper}
  from "../docs/frank-wolfe-strongly-convex-lower-bound/widgets/lb.mjs";

// This code runs in the reader's browser, independently of the Lean formalization. The tests
// compare what the widget draws with the statements of the entry.

test("fixed-point arithmetic", () => {
  for (const bits of PRECISIONS.filter((b) => b)) {
    const K = fixed(bits), two = K.of(2), root = K.sqrt(two);
    const error = K.sub(K.mul(root, root), two);
    assert(error <= 0n && -error < 8n, `sqrt 2 with ${bits} bits`);
    assert.equal(K.num(K.div(K.of(1), K.of(3))), 1 / 3);
    assert.equal(K.num(K.sub(K.of(1, 4), K.of(1))), -0.75);
  }
});

test("the construction of Theorem 6", () => {
  for (const T of HORIZONS) {
    const {u, v} = backward(T), N = u.length - 1;
    assert(u[N] > 0.1 && u[N - 1] <= 0.1);
    assert(N - 1 >= T, "at least T slow steps");
    assert(u[N - 1] >= 1 / 18, "the starting residual");
    for (let k = 0; k < N; k++) { // Lemma 15: the coefficient stays in [1, 5/2]
      const c = (v[k] - 1 + (4 / 3) * u[k]) / u[k] ** 2;
      assert(c >= 1 && c <= 2.5, `coefficient ${c} at T = ${T}, k = ${k}`);
    }
  }
});

test("the exact trajectory lies between Theorem 6 and Proposition 3", () => {
  for (const T of HORIZONS) {
    const I = instance(T, 0, 10);
    assert.equal(I.exact.R.length, I.K + 2);
    for (let t = 0; t <= I.K; t++) {
      const h = I.exact.R[t] ** 2;
      assert(h <= upper(I.r0, t) * (1 + 1e-9) && t * t * h <= 1, `upper bound at t = ${t}`);
      if (t <= T) assert(h >= lower(t), `lower bound at t = ${t}`);
    }
  }
});

test("enough bits follow the construction through the horizon; floats do not", () => {
  for (const [T, bits] of [[50, 128], [200, 256], [500, 1024], [1000, 2048]]) {
    const I = instance(T, bits, T + 20);
    assert(I.leaves > T, `${bits} bits leave at ${I.leaves}, horizon ${T}`);
    for (let t = 0; t <= T; t++) {
      assert(Math.abs(I.computed.R[t] / I.exact.R[t] - 1) < 1e-3, `t = ${t}`);
      assert(I.computed.R[t] ** 2 >= lower(t));
    }
  }
  for (const T of HORIZONS) {
    const I = instance(T, 0, 200);
    assert(I.leaves > 30 && I.leaves < 60, `floats leave at ${I.leaves}`);
  }
  for (const bits of [128, 256, 512]) { // about one bit per step
    const I = instance(1000, bits, bits + 20);
    assert(I.leaves > bits - 30 && I.leaves <= bits, `${bits} bits leave at ${I.leaves}`);
  }
});

test("runs from other starting points stay in the disk and below Proposition 3", () => {
  for (const x0 of [[0.55, -0.35], [-0.9, 0.1], [0, 0], [0.3, 0.9], [0, 0.995]]) {
    const {R, pts} = run(x0, 2000), r0 = R[0];
    for (let t = 0; t < R.length; t++) {
      assert(Math.hypot(...pts[t]) <= 1 + 1e-12);
      assert(R[t] ** 2 <= upper(r0, t) * (1 + 1e-9), `x0 = ${x0}, t = ${t}`);
    }
  }
});
