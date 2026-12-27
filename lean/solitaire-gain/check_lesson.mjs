// Run the actual rules embedded in the offline lesson, without a browser.
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {runInNewContext} from 'node:vm';

const page = new URL('../../output/html/solitaire-gain-ja.html', import.meta.url);
const source = readFileSync(page, 'utf8').match(/<script id="model">([\s\S]*?)<\/script>/);
assert.ok(source);
const {initial, legal, apply, explore, played, line, inverseMoves, C, pop} =
  runInNewContext(source[1] + '\n({initial, legal, apply, explore, played, line, inverseMoves, C, pop})');

// Check both complete searches, counting a board once across all initial holes.
// Each pair gives [reachable positions, terminal positions].
const sizesG = [[260,74], [544,143], [1057,278], [1960,534], [3487,1009], [5972,1853], [9876,3286]];
const sizesH = [[182,63], [304,113], [476,189], [711,299], [1022,452], [1423,658], [1929,928]];
for (let n = 9; n <= 15; n++) {
  for (const g of [true, false]) {
    const result = explore(n, g);
    assert.deepEqual([result.states, result.ends], (g ? sizesG : sizesH)[n - 9]);
    assert.equal(result.max, g ? n - 5 : n - 3);
    let p = initial(n, 4);
    for (const move of line.slice(0, g ? 4 : 2)) {
      assert.ok(legal(n, g, p).some(m => m.join() === move.join()));
      p = apply(p, move);
    }
    assert.equal(legal(n, g, p).length, 0);
    assert.equal(pop(p), result.max);
  }
  const outcomes = new Set();
  function reverse(p) {
    const moves = legal(n, true, p);
    if (!moves.length) outcomes.add(pop(p));
    for (const m of moves) reverse(apply(p, m));
  }
  reverse(C);
  assert.deepEqual([...outcomes].sort(), [2,3]);
  console.log(n, explore(n, true).max, explore(n, false).max, '[' + [...outcomes].sort().join(', ') + ']');
}
assert.deepEqual([...explore(9, true).byHole], [4,4,4,4,4,4,4,4,4]);
assert.deepEqual([...explore(9, false).byHole], [5,6,5,4,6,5,5,5,5]);
assert.equal(inverseMoves.length, 7);
assert.equal(new Set(inverseMoves.map(m => apply(C, m))).size, 6);
// The two-jump continuation is a choice. Count longer plays, keeping move order.
const lengths = new Map();
function finish(p, steps) {
  const moves = legal(9, true, p);
  if (!moves.length) lengths.set(steps, (lengths.get(steps) ?? 0) + 1);
  for (const m of moves) finish(apply(p, m), steps + 1);
}
finish(played(9, 2), 0);
assert.deepEqual(lengths, new Map([[2, 4], [3, 4], [4, 2]]));
// Reversing a successful game on H must leave a peg at its starting hole.
let reversed = played(9, 2) ^ 511;
for (const move of [line[1], line[0]]) {
  assert.ok(legal(9, false, reversed).some(m => m.join() === move.join()));
  reversed = apply(reversed, move);
}
assert.equal(reversed, 1 << 4);
