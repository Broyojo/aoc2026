# Advent of Code 2026 in Lean

Each day is one file that computes both answers and proves they are correct against a
formal spec of the puzzle. Plain Lean 4 (4.36.0), no Mathlib. The goal is the smallest
total amount of Lean that still compiles, gives the right answers, and is properly formalized.

- `Aoc.lean`: shared library: list lemmas, `CountUpTo` ("the number of X"), and `Grid` (parsing maps).
- `dayN/Main.lean`: the spec, the algorithm, the proof, and `main`, which prints part 1 and part 2.

Inputs (`dayN/N.txt`) are not committed; Advent of Code asks people not to share them.

```
lake build       # check every proof and compile each day
lake exe day4    # print a day's answers (run from the repo root)
```

## What is proved, and what you trust

For every day, Lean checks (no `sorry`, no `native_decide`, only the axioms `propext`,
`Classical.choice`, `Quot.sound`):

- **Correct:** each printed answer comes out of a function whose type is the spec, so it cannot be
  returned without a proof that it meets the spec. This holds for every input, not just ours.
- **Total:** every `solve` always returns: no fuel limits, no fallbacks, no `partial`/`unsafe`.
  (Days 1 and 12 can return "no answer" only together with a proof that none exists. Day 12's fast
  path rests on run-time checks; if one fails it falls back to a proved breadth-first search of the whole
  map, which is correct but far too slow for the real input.)
- **Unique:** the spec allows only one answer (`Ans.unique`, `walk_correct`/`greedy_correct`,
  `solve_unique`, `IsMin.unique`, `SumOf.unique`, `IsPassword.unique`, `Total.unique`, `Repair.unique`, `ProdOf.unique`, `Count.unique`, `Fewest.unique`; day 6's and day 7's types say every valid answer equals the one returned).

What you still trust:

- **The specs match the puzzle text.** They are written to be short enough to check by eye,
  including the parsing they start from (`parse`, `Grid.parse`, one number per line).
- **Lean itself:** the kernel and the compiler that runs `main`.

| Day | Spec | Answers |
|---|---|---|
| 1 | The product of 3 different ids, each strictly more (part 1) / less (part 2) common than every other id. Returns the answer with a proof, or a proof that none exists (a tie at the cutoff). | 689672100, 157068288 |
| 2 | `Walk` (part 1) and `Greedy` (part 2) say, step by step, how the robot moves. Proved: the formula gives a valid run, and every valid run has the same distance. | 3963, 6427 |
| 3 | Squares as sets of 4 tree corners, grid-aligned (part 1) or any rotation (part 2). Proved: the answer lists every square exactly once. | 281, 944 |
| 4 | `Prints w s`: repeating instructions `w` matches every known colour of barcode `s`. `IsMin s k`: some `w` of length `k` prints `s`, and none is shorter. Sum over lines (part 1); all lines joined into one barcode (part 2). | 7843, 1581 |
| 5 | `press`: each button exactly as described, on the decimal digits shown. `Reachable`: shown after at most 3 presses from 0 (part 1); `Reachable4`: after any number of presses, where a press that would exceed 4 digits does nothing (part 2). `SumOf`: the sum of all such numbers, each once. Part 2 marks reachable numbers until the marked set is closed under every button; each round marks a new number, so it provably always finishes. | 26802, 38501760 |
| 6 | `Placed`: the lights sit one per point of a square grid, wired exactly when one step apart. `IsMiddle`: the light at the centre (part 1). `IsAt`: with lights 1, 2, 3 at the given points (any turn or flip), where light 2026 is (part 2). Proved: every placement agrees on these, so the answer returned is the only one (if the manual describes a grid at all). | 1480, 38,37 |
| 7 | `Sat`: a placement of every name (rational points, since "exactly halfway" can be a half point) where every instruction holds. `Located t a`: some placement satisfies all instructions, and every one puts `t` at `a`. Solved by Gauss–Jordan elimination, proved complete: the answer comes with its proof, or with a proof that the instructions don't pin `t` to one point. `SHOVEL` (part 1), `X` (part 2). | 14500,16325, 19344,15159 |
| 8 | `step`/`ext`: the string after each step, copying the `n` letters from the `n`th, reversed, to the end. `IsPassword`: the `len` letters from the start, read once the string is long enough. Part 2 adds 10^14 to the start: each letter is traced back through the step that copied it, without building the string. | vhmwnmfnvhmfctvh, mwnctmhmwnctvhfm |
| 9 | `Excl`: a shape is ruled out at a tile if it points off the board or into an obstruction, or towards a tile whose remaining shapes all disagree. `Known`: every other shape is ruled out and this one isn't; `Total` sums their print times (part 1). `Valid`: a full repair where neighbours agree on every connection and all traces are connected, so they form one closed loop; `Repair v`: one exists, and every one takes `v` to print (part 2). The search is proved complete, so uniqueness is proved, not assumed. | 7949369805, 8699156735 |
| 10 | `Move`: one robot steps onto an open tile no robot is on (part 1). `Bcast`: one direction for all; each robot moves if that tile is open and free (part 2). `MinRun`: some `n`-instruction run puts every robot on its own shelter, and no run is shorter. `ProdOf`: the product over regions. Lower bounds come from distances to the nearest shelter: their sum (part 1) or maximum (part 2). The distances are checked at run time to drop by at most 1 per step; if the check failed, the bound would fall back to 0, still correct but slow. Searches: depth-first (part 1), and breadth-first with pruning by the bound (part 2). A pigeonhole cap on the number of positions makes both total, including a proof when no run exists. | 37021630464, 677055600 |
| 11 | `step`: `acc + X` or `X - acc`, only when the optional `acc < Y` / `acc > Y` holds; `run` folds the program (part 1: `run prog 2026`). `Count f v n`: a duplicate-free list of exactly the integers `x` with `f x = v` has length `n` (part 2: `Count (run prog) 2026 n`). Algorithm: count inputs per interval of accumulator values, splitting at each condition and shifting or reflecting each piece; every step is proved to preserve `Count` at every value. | 16035002, 126962932793178 |
| 12 | `opn k X r c`: whether cell `(r, c)` of a level-`k` block of room `X` is empty. Level 0 is the room's mundane plan; level `k + 1` is its recursive template, with a level-`k` block per letter. The workshop is room `T` at level 9 (eight expansions, then mundane), a 19^10-wide grid. `Walk`: steps up, down, left or right on empty cells. `Fewest m`: some walk from the leftmost column to the rightmost takes `m` steps, and none takes fewer (part 1; part 2 is the final star, with no answer). The proof gives every block a distance label from each of its four middle doorways and from its whole west side. These are computed only at doorways, level by level, and run-time checks make them exact everywhere: each label grows by at most 1 per step, every value is realized by a walk, and edge cells other than doorways are unreachable. The proof is in `step_good`. | 936519990086156, — |
