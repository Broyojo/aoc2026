import Aoc
open Aoc

/-! Day 3: count squares whose four corners are trees. Part 1: sides along the grid.
Part 2: any rotation. Spec: `trees`, `corners`, `IsSquare`, and the type of `solve`. -/

abbrev Point := Int × Int  -- (row, column)

/-- A tree wherever the map has `#`. -/
def trees (g : Grid) (p : Point) : Bool := (g.getI? p).any (· == '#')

/-- Walking round the square from `p` with first side `(a, b)`: `p`, `p+v`, `p+v+w`, `p+w`,
where `w = (-b, a)` is `v` turned 90°. -/
def corners : Point → Point → List Point
  | (x, y), (a, b) => [(x, y), (x + a, y + b), (x + a - b, y + b + a), (x - b, y + a)]

/-- `S` is the four corners (in any order) of a square whose corners are all trees,
with sides along the grid if `axis`. -/
def IsSquare (axis : Bool) (t : Point → Bool) (S : List Point) : Prop :=
  (∀ q ∈ S, t q) ∧ ∃ p a b, (a, b) ≠ (0, 0) ∧ (axis → a = 0 ∨ b = 0) ∧ S.Perm (corners p (a, b))

/-! Each square has exactly one corner `p` with first side `(a, b)`, `a > 0`, `b ≥ 0`. -/

theorem corners_rotate (x y a b : Int) : (corners (x + a, y + b) (-b, a)).Perm (corners (x, y) (a, b)) := by
  have := List.perm_append_comm (l₁ := [(x, y)]) (l₂ := (corners (x, y) (a, b)).tail); simp [corners] at *; grind

theorem exists_canon (x y a b : Int) (hv : (a, b) ≠ (0, 0)) : ∃ p a' b', 0 < a' ∧ 0 ≤ b' ∧
    ((a = 0 ∨ b = 0) → (a' = 0 ∨ b' = 0)) ∧ (corners p (a', b')).Perm (corners (x, y) (a, b)) := by
  have r1 := corners_rotate x y a b
  have r2 := corners_rotate (x + a) (y + b) (-b) a
  have r3 := corners_rotate (x + a + -b) (y + b + a) (-a) (-b)
  simp only [ne_eq, Prod.mk.injEq] at hv
  by_cases h0 : 0 < a ∧ 0 ≤ b; · exact ⟨_, a, b, h0.1, h0.2, id, .refl _⟩
  by_cases h1 : 0 ≤ a ∧ b < 0; · exact ⟨_, _, _, by omega, by omega, by omega, r1⟩
  by_cases h2 : a < 0 ∧ b ≤ 0; · exact ⟨_, _, _, by omega, by omega, by omega, r2.trans r1⟩
  exact ⟨_, _, _, by omega, by omega, by omega, (r3.trans r2).trans r1⟩

theorem canon_unique {x y a b x' y' a' b' : Int} (ha : 0 < a) (hb : 0 ≤ b) (ha' : 0 < a') (hb' : 0 ≤ b')
    (h : (corners (x, y) (a, b)).Perm (corners (x', y') (a', b'))) : (x, y) = (x', y') ∧ (a, b) = (a', b') := by
  have := h.mem_iff (a := (x', y')); have := h.mem_iff (a := (x, y))
  have := h.mem_iff (a := (x' + a', y' + b')); have := h.mem_iff (a := (x' - b', y' + a'))
  simp [corners] at *; omega

/-! The algorithm: try every pair of trees `p, q` as a corner and the next one round. -/

/-- The square with corners `p` and `q` next to each other. -/
def side : Point × Point → List Point | ((x, y), (x', y')) => corners (x, y) (x' - x, y' - y)

def descs (axis : Bool) (t : Point → Bool) (ts : List Point) : List (Point × Point) :=
  (ts.flatMap fun p => ts.map (p, ·)).filter fun (p, q) => 0 < q.1 - p.1 && 0 ≤ q.2 - p.2 && (!axis || q.2 == p.2) && (side (p, q)).all t

theorem count_correct (axis t) {ts : List Point} (hn : ts.Nodup) (hm : ∀ p, p ∈ ts ↔ t p) :
    CountUpTo List.Perm (IsSquare axis t) (descs axis t ts).length := by
  refine CountUpTo.of_canon _ side ((nodup_flatMap_of_key Prod.fst hn (fun p _ => hn.map _ fun _ _ h e => h (Prod.mk.inj e).2)
    (by simp; grind)).filter _) ?_ ?_ ?_ ?_
  · rintro ⟨⟨x, y⟩, ⟨x', y'⟩⟩ hd; simp [descs] at hd
    exact ⟨by grind, (x, y), x' - x, y' - y, by grind, by grind, .refl _⟩
  · rintro S ⟨ht, ⟨x, y⟩, a, b, hv, hx, hS⟩
    obtain ⟨⟨x', y'⟩, a', b', ha, hb, hr, hp⟩ := exists_canon x y a b hv
    have := fun q hq => ht q ((hS.trans hp.symm).mem_iff.2 hq)
    exact ⟨((x', y'), (a' + x', b' + y')), by simp [descs, hm, side, corners] at this ⊢; grind, by simpa [side] using hS.trans hp.symm⟩
  · rintro ⟨⟨x, y⟩, ⟨x', y'⟩⟩ hd ⟨⟨u, v⟩, ⟨u', v'⟩⟩ hd' hP
    simp [descs] at hd hd'; have := canon_unique (by omega) (by omega) (by omega) (by omega) hP; simp at this; grind
  · rintro S T hST ⟨ht, p, a, b, hv, hx, hT⟩
    exact ⟨fun q hq => ht q (hST.mem_iff.1 hq), p, a, b, hv, hx, hST.trans hT⟩

/-- The answer, with the proof that it is the number of squares (each set of corners once). -/
def solve (axis : Bool) (g : Grid) : {n // CountUpTo List.Perm (IsSquare axis (trees g)) n} :=
  ⟨_, count_correct axis (trees g) (g.nodup_cells _) (g.mem_cells _)⟩

/-- There is only one such number. -/
theorem solve_unique (axis g n) (h : CountUpTo List.Perm (IsSquare axis (trees g)) n) : n = (solve axis g).val :=
  CountUpTo.unique ⟨.refl, .symm, .trans⟩ h (solve axis g).2

#guard (solve true (.parse "#.###\n.##.#\n##.##\n.#.#.\n.##.#")).val == 1
#guard (solve true (.parse "#.#.#\n.....\n#.#.#\n.....\n#.#.#")).val == 5
#guard (solve true (.parse "#####\n#####\n#####\n#####\n#####")).val == 30
#guard (solve false (.parse "..#....\n....#..\n.#....#\n...#...\n#....#.\n..#....\n....#..")).val == 6
#guard (solve false (.parse "#.###\n.##.#\n##.##\n.#.#.\n.##.#")).val == 5
#guard (solve false (.parse "#######\n#######\n#######\n#######\n#######\n#######\n#######")).val == 196

def main : IO Unit := do
  let g := Grid.parse (← IO.FS.readFile "day3/3.txt")
  IO.println s!"{(solve true g).val} {(solve false g).val}"
