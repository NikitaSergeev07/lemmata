import assert from "node:assert/strict";
import fs from "node:fs";
import {test} from "node:test";

// The widgets of the Frank–Wolfe entries typeset their text with the same block of code. A
// widget is one self-contained module, so the block is repeated; this test keeps the copies equal.
const WIDGETS = [
  "conditional-gradient-basics/widgets/lin.mjs",
  "frank-wolfe-beyond-short-steps/widgets/pd.mjs",
  "frank-wolfe-curvature-lower-bounds/widgets/cv.mjs",
  "frank-wolfe-local-dual-sharpness/widgets/fw.mjs",
  "frank-wolfe-prescribed-smoothness/widgets/fs.mjs",
  "frank-wolfe-strongly-convex-lower-bound/widgets/lb.mjs",
];
const START = "// --- math in the widget ---\n", END = "// --- end of the math block ---\n";
const source = (w) => fs.readFileSync(new URL(`../docs/${w}`, import.meta.url), "utf8");
const block = (text) => text.slice(text.indexOf(START), text.indexOf(END) + END.length);

test("the math block is the same in every widget", () => {
  const first = block(source(WIDGETS[0]));
  assert(first.startsWith(START) && first.endsWith(END) && first.length > 2000);
  for (const w of WIDGETS) assert.equal(block(source(w)), first, w);
});

test("the widgets load without a document", async () => {
  for (const w of WIDGETS) {
    const mod = await import(`../docs/${w}`);
    assert.equal(typeof mod.default.render, "function", w);
  }
});

test("no raw TeX or plain-text formulas are left in the texts of the widgets", () => {
  for (const w of WIDGETS) {
    const text = source(w), code = text.slice(text.indexOf(END));
    // text that reaches the reader: everything passed to textContent, fillText or typeset
    for (const line of code.split("\n")) {
      if (/^\s*\/\//.test(line)) continue;
      assert(!/[₀₁₂ᵢᵗ²⋆]/.test(line.replace(/\/\/.*$/, "")), `${w}: ${line.trim().slice(0, 80)}`);
      assert(!/fillText\(/.test(line), `${w} draws text without the math block: ${line.trim().slice(0, 80)}`);
    }
  }
});
