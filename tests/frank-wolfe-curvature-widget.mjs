import assert from "node:assert/strict";
import {test} from "node:test";
import {EXPONENTS, STARTS, T_MAX, atom, constants, inBall, leaves, run, slowStart}
  from "../docs/frank-wolfe-curvature-lower-bounds/widgets/cv.mjs";

// This code runs in the reader's browser, independently of the Lean formalization. The tests
// compare what the widget draws with the statements of the entry.

const close = (a, b, tol) => Math.abs(a - b) <= tol * Math.max(1, Math.abs(b));

test("the constants of the entry", () => {
  for (const p of [2, ...EXPONENTS]) {
    const {q, alpha, C, D, limit, slope} = constants(p), F = (y) => y ** -(q - 1) - y / p;
    assert(close(1 / p + 1 / q, 1, 1e-12) && close(alpha, 1 / q, 1e-12));
    assert(close(F(C), C, 1e-12), "C_p is the fixed point of F");
    assert(close((F(C + 1e-6) - F(C - 1e-6)) / 2e-6, slope, 1e-6), "F'(C_p) = -2/(p - 1)");
    assert(close(D, (C * (p - 1) * (3 * p + 1)) / (2 * p * (p + 1) ** 2), 1e-12));
    assert(close(limit, (4 * alpha * C * C) ** (-1 / alpha), 1e-12), "the limit of Theorem 4");
  }
  assert(close(constants(2).limit, 9 / 16, 1e-12));
});

test("one step is the closed form of Proposition 7", () => {
  for (const p of EXPONENTS) for (const [u, w] of [[0.3, 0.1], [0.05, -0.02], [0.2, 0.004], [0.6, -0.3]]) {
    const q = p / (p - 1), M = (u ** q + Math.abs(w) ** q) ** (1 / q);
    const v = [u ** (q - 1) / M ** (q - 1), (-Math.sign(w) * Math.abs(w) ** (q - 1)) / M ** (q - 1)];
    const d = [v[0] - 1 + u, v[1] - w], gamma = (M - u + u * u + w * w) / (d[0] ** 2 + d[1] ** 2);
    assert(gamma > 0 && gamma <= 1);
    const a = atom(p, [1 - u, w]), {pts} = run(p, [1 - u, w], 1);
    assert(close(a[0], v[0], 1e-12) && close(a[1], v[1], 1e-12));
    assert(close(Math.abs(a[0]) ** p + Math.abs(a[1]) ** p, 1, 1e-12), "the atom is on the sphere");
    assert(close(1 - pts[1][0], u - gamma * d[0], 1e-12) && close(pts[1][1], w + gamma * d[1], 1e-12));
  }
});

test("from the slow start the scaled gap tends to the limit of Theorem 4 when p ≥ 3", () => {
  for (const p of EXPONENTS.filter((p) => p >= 3)) for (const u0 of STARTS) {
    const x0 = slowStart(p, u0), {limit, beta, C} = constants(p);
    assert(inBall(p, x0), "Lemma 11");
    const {H, Y} = run(p, x0);
    for (let t = 0; t < T_MAX; t++) assert(H[t + 1] <= H[t], "the gap decreases");
    assert.equal(leaves(p, Y), -1, "Proposition 13");
    assert(close(Y[T_MAX], C, 2e-3));
    assert(close((H[T_MAX] * T_MAX ** beta) / limit, 1, 0.02), `p = ${p}, u0 = ${u0}`);
  }
});

test("below three the slow start does not stay slow", () => {
  for (const u0 of STARTS) {
    const {H, Y} = run(2.5, slowStart(2.5, u0)), {limit, beta} = constants(2.5);
    assert(leaves(2.5, Y) > 0 && leaves(2.5, Y) < 100);
    assert(H[T_MAX] * T_MAX ** beta < limit / 100);
  }
});

test("for p > 3, runs from a grid of other starting points reach the same level", () => {
  for (const p of EXPONENTS.filter((p) => p > 3)) {
    const {limit, beta} = constants(p);
    for (let i = -4; i <= 4; i++) for (const j of [-4, -2, -1, 1, 2, 4]) {
      const x0 = [i / 5, j / 5];
      if (!inBall(p, x0)) continue;
      const {H, pts} = run(p, x0);
      for (const x of pts) assert(Math.abs(x[0]) ** p + Math.abs(x[1]) ** p <= 1 + 1e-12);
      assert(close((H[T_MAX] * T_MAX ** beta) / limit, 1, 0.03), `p = ${p}, x0 = ${x0}`);
    }
  }
});
