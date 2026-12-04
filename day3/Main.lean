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
  have : corners (x + a, y + b) (-b, a) = [(x + a, y + b), (x + a - b, y + b + a), (x - b, y + a)] ++ [(x, y)] := by
    simp only [corners, List.cons_append, List.nil_append, List.cons.injEq, Prod.mk.injEq, and_true, true_and]; omega
  exact this ▸ List.perm_append_singleton _ _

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
  have h1 := h.mem_iff.2 (by simp [corners] : (x', y') ∈ _)
  have h2 := h.mem_iff.1 (by simp [corners] : (x, y) ∈ _)
  have h3 := h.mem_iff.2 (by simp [corners] : (x' + a', y' + b') ∈ _)
  have h4 := h.mem_iff.2 (by simp [corners] : (x' - b', y' + a') ∈ _)
  simp only [corners, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1 h2 h3 h4 ⊢
  omega

/-! The algorithm: try every pair of trees `p, q` as a corner and the next one round. -/

def descs (axis : Bool) (t : Point → Bool) (ts : List Point) : List (Point × Point) :=
  ts.flatMap fun p => ts.filterMap fun q =>
    if 0 < q.1 - p.1 && 0 ≤ q.2 - p.2 && (!axis || q.2 == p.2) &&
        t (q.1 - (q.2 - p.2), q.2 + (q.1 - p.1)) && t (p.1 - (q.2 - p.2), p.2 + (q.1 - p.1))
    then some (p, (q.1 - p.1, q.2 - p.2)) else none

theorem mem_descs {axis t ts} (hm : ∀ p, p ∈ ts ↔ t p) (x y a b : Int) : ((x, y), (a, b)) ∈ descs axis t ts ↔
    0 < a ∧ 0 ≤ b ∧ (axis → b = 0) ∧ ∀ q ∈ corners (x, y) (a, b), t q := by
  simp only [descs, corners, List.mem_flatMap, List.mem_filterMap, Option.ite_none_right_eq_some,
    Option.some.injEq, Prod.mk.injEq, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    beq_iff_eq, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, hm]
  constructor
  · rintro ⟨⟨x, y⟩, hp, ⟨x', y'⟩, hq, ⟨⟨⟨⟨h1, h2⟩, hx⟩, h3⟩, h4⟩, ⟨rfl, rfl⟩, rfl, rfl⟩
    simp only at *
    refine ⟨h1, h2, by cases axis <;> simp_all <;> omega, hp, ?_, ?_, h4⟩
    · rwa [show (x + (x' - x), y + (y' - y)) = (x', y') by simp only [Prod.mk.injEq]; omega]
    · rwa [show (x + (x' - x) - (y' - y), y + (y' - y) + (x' - x)) = (x' - (y' - y), y' + (x' - x)) by
        simp only [Prod.mk.injEq]; omega]
  · rintro ⟨ha, hb, hx, h0, h1, h2, h3⟩
    refine ⟨(x, y), h0, (x + a, y + b), h1, ?_⟩
    simp only [show x + a - x = a by omega, show y + b - y = b by omega]
    exact ⟨⟨⟨⟨⟨ha, hb⟩, by cases axis <;> simp_all⟩, h2⟩, h3⟩, by simp⟩

theorem nodup_descs (axis t) {ts : List Point} (hn : ts.Nodup) : (descs axis t ts).Nodup := by
  refine nodup_flatMap_of_key Prod.fst hn (fun p _ => nodup_filterMap_of_inj hn ?_) ?_
  · intro q q' d hq hq'
    split at hq <;> split at hq' <;> simp only [Option.some.injEq, reduceCtorEq] at hq hq'
    subst hq; simp only [Prod.mk.injEq] at hq'; exact Prod.ext (by omega) (by omega)
  · intro p d hd
    obtain ⟨q, -, hq⟩ := List.mem_filterMap.1 hd
    split at hq <;> simp only [Option.some.injEq, reduceCtorEq] at hq
    subst hq; rfl

theorem count_correct (axis t) {ts : List Point} (hn : ts.Nodup) (hm : ∀ p, p ∈ ts ↔ t p) :
    CountUpTo List.Perm (IsSquare axis t) (descs axis t ts).length := by
  refine CountUpTo.of_canon _ (fun d => corners d.1 d.2) (nodup_descs axis t hn) ?_ ?_ ?_ ?_
  · rintro ⟨⟨x, y⟩, ⟨a, b⟩⟩ hd
    obtain ⟨ha, -, hx, ht⟩ := (mem_descs hm x y a b).1 hd
    exact ⟨ht, _, a, b, by simp; omega, fun h => .inr (hx h), .refl _⟩
  · rintro S ⟨ht, ⟨x, y⟩, a, b, hv, hx, hS⟩
    obtain ⟨⟨x', y'⟩, a', b', ha, hb, hr, hp⟩ := exists_canon x y a b hv
    have hS' := hS.trans hp.symm
    refine ⟨((x', y'), (a', b')), (mem_descs hm _ _ _ _).2 ⟨ha, hb, ?_, fun q hq => ht q (hS'.mem_iff.2 hq)⟩, hS'⟩
    intro h; have := hr (hx h); omega
  · rintro ⟨⟨x, y⟩, ⟨a, b⟩⟩ hd ⟨⟨x', y'⟩, ⟨a', b'⟩⟩ hd' hP
    have h := (mem_descs hm _ _ _ _).1 hd; have h' := (mem_descs hm _ _ _ _).1 hd'
    obtain ⟨e1, e2⟩ := canon_unique h.1 h.2.1 h'.1 h'.2.1 hP
    rw [e1, e2]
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
