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

| Day | Spec | Answers |
|---|---|---|
| 1 | The product of 3 different ids that no other id beats on count (most / least common). Returns the answer with a proof, or a proof that none exists. | 689672100, 157068288 |
| 2 | `Walk` (part 1) and `Greedy` (part 2) say, step by step, how the robot moves. Proved: the formula gives a valid run, and every valid run has the same distance. | 3963, 6427 |
| 3 | Squares as sets of 4 tree corners, grid-aligned (part 1) or any rotation (part 2). Proved: the answer lists every square exactly once. | 281, 944 |
| 4 | `Prints w s`: repeating instructions `w` matches every known colour of barcode `s`. `IsMin s k`: some `w` of length `k` prints `s`, and none is shorter. Sum over lines (part 1); all lines joined into one barcode (part 2). | 7843, 1581 |
