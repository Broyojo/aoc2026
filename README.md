# Advent of Code Lean proofs

Plain Lean 4 (tested on 4.36.0), no Mathlib. Run each from its own folder.

## day1 (input: 1.txt)

| File | What it is | Run | Prints |
|---|---|---|---|
| MostCommon.lean | Product of the 3 most common ids. Full guarantee: answer with proof, or proof none exists. | `lean --run MostCommon.lean` | 689672100 |
| LeastCommon.lean | Same, for the 3 least common ids. | `lean --run LeastCommon.lean` | 157068288 |
| Top3Induction.lean | Longer version proved by induction (always succeeds given 3 distinct ids). | `lean Top3Induction.lean` | (checks only) |
| GuessAndCheck.lean | Simplest version: sound only. | `lean GuessAndCheck.lean` | (checks only) |
| Small.lean | 10-line proof-carrying version: sound only. | `lean Small.lean` | (checks only) |
| Full.lean | 28-line version with brute-force fallback. | `lean Full.lean` | (checks only) |

## day2 (input: 2.txt)

| File | What it is | Run | Prints |
|---|---|---|---|
| Part1.lean | Robot distance; formula proved equal to the literal walk. | `lean --run Part1.lean` | 3963 |
| Part2.lean | Elves' greedy rearrangement; proved correct and unique. | `lean --run Part2.lean` | 6427 |

## day3 (input: 3.txt)

| File | What it is | Run | Prints |
|---|---|---|---|
| Part1.lean | Count tree squares by pairing trees within a row. Proved: the result lists every square exactly once (general theorem, any map), and that count is unique. | `lean --run Part1.lean` | 281 |
| Part2.lean | Squares at any rotation. Each square has exactly one corner and side vector with the side pointing down and not left, so every pair of trees is tried once. Proved: the result lists every square exactly once, where a square is a set of 4 trees (order doesn't matter), and that count is unique. | `lean --run Part2.lean` | 944 |
