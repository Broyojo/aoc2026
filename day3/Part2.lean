/-
  Day 3, part 2: count squares at any rotation whose four corners are all trees.

  What you have to trust (the spec): `Point`, `Map`, `ofLines`, `corners`, `IsSquare`, `IsCount`.
  Lean checks the rest: `count_correct` (the algorithm's answer is the number of squares,
  for any map) and `IsCount.unique` (that number is well defined).
-/

/-- `(row, column)`. -/
abbrev Point := Int × Int

/-- `t p` is true when there is a tree at `p`. -/
abbrev Map := Point → Bool

/-- Read the puzzle text: `#` is a tree; anything else, or off the map, is not. -/
def ofLines (g : Array (Array Char)) : Map := fun (r, c) =>
  if 0 ≤ r ∧ 0 ≤ c then (g[r.toNat]?.bind (·[c.toNat]?)) == some '#' else false

/-- The corners of the square that starts at `p` and has first side `v`. Walking round it:
`p`, `p + v`, `p + v + w`, `p + w`, where `w = (-b, a)` is `v = (a, b)` turned 90°. -/
def corners : Point → Point → List Point
  | (x, y), (a, b) => [(x, y), (x + a, y + b), (x + a - b, y + b + a), (x - b, y + a)]

/-- `S` lists, in some order, the corners of a square (of any size and rotation), and all are trees. -/
def IsSquare (t : Map) (S : List Point) : Prop :=
  (∀ q ∈ S, t q = true) ∧ ∃ p v, v ≠ (0, 0) ∧ S.Perm (corners p v)

/-- `n` is the number of squares: some list `L` names every square (as a reordering of one entry)
and has no two entries that are the same square; `n` is its length. -/
def IsCount (t : Map) (n : Nat) : Prop :=
  ∃ L : List (List Point), (∀ S, IsSquare t S ↔ ∃ T ∈ L, S.Perm T) ∧
    L.Pairwise (fun S T => ¬ S.Perm T) ∧ L.length = n

/-! ## The count is well defined -/

/-- Erasing `y` leaves only things not related to `y`. -/
theorem not_rel_of_mem_erase {α} [DecidableEq α] {R : α → α → Prop} (symm : ∀ {a b}, R a b → R b a) :
    ∀ {l : List α} {y u : α}, l.Pairwise (fun a b => ¬ R a b) → y ∈ l → u ∈ l.erase y → ¬ R y u
  | z :: zs, y, u, hp, hy, hu => by
    rw [List.pairwise_cons] at hp
    by_cases e : z = y
    · subst e; rw [List.erase_cons_head] at hu; exact hp.1 u hu
    · rw [List.erase_cons_tail (by simpa using e)] at hu
      have hy' : y ∈ zs := by simpa [Ne.symm e] using hy
      rcases List.mem_cons.1 hu with rfl | hu
      · exact fun h => hp.1 y hy' (symm h)
      · exact not_rel_of_mem_erase symm hp.2 hy' hu

/-- Two lists that each name every class of an equivalence once have the same length. -/
theorem length_eq_of_classes {α} [DecidableEq α] {R : α → α → Prop}
    (refl : ∀ a, R a a) (symm : ∀ {a b}, R a b → R b a) (trans : ∀ {a b c}, R a b → R b c → R a c) :
    ∀ {L₁ L₂ : List α}, L₁.Pairwise (fun a b => ¬ R a b) → L₂.Pairwise (fun a b => ¬ R a b) →
      (∀ x ∈ L₁, ∃ y ∈ L₂, R x y) → (∀ y ∈ L₂, ∃ x ∈ L₁, R x y) → L₁.length = L₂.length
  | [], L₂, _, _, _, h₂ => by
    cases L₂ with
    | nil => rfl
    | cons y _ => obtain ⟨_, hx, _⟩ := h₂ y (by simp); cases hx
  | x :: xs, L₂, p₁, p₂, h₁, h₂ => by
    obtain ⟨y, hy, hxy⟩ := h₁ x (by simp)
    rw [List.pairwise_cons] at p₁
    have := length_eq_of_classes refl symm trans (L₁ := xs) (L₂ := L₂.erase y) p₁.2
      (p₂.sublist List.erase_sublist)
      (fun z hz => by
        obtain ⟨u, hu, hzu⟩ := h₁ z (by simp [hz])
        by_cases e : u = y
        · subst e; exact absurd (trans hxy (symm hzu)) (p₁.1 z hz)
        · exact ⟨u, (List.mem_erase_of_ne e).2 hu, hzu⟩)
      (fun u hu => by
        obtain ⟨z, hz, hzu⟩ := h₂ u (List.mem_of_mem_erase hu)
        rcases List.mem_cons.1 hz with rfl | hz
        · exact absurd (trans (symm hxy) hzu) (not_rel_of_mem_erase symm p₂ hy hu)
        · exact ⟨z, hz, hzu⟩)
    rw [List.length_cons, this, List.length_erase_of_mem hy]
    have : 0 < L₂.length := List.length_pos_of_mem hy
    omega

theorem IsCount.unique {t : Map} {n m : Nat} (h₁ : IsCount t n) (h₂ : IsCount t m) : n = m := by
  obtain ⟨L₁, i₁, p₁, rfl⟩ := h₁
  obtain ⟨L₂, i₂, p₂, rfl⟩ := h₂
  exact length_eq_of_classes List.Perm.refl List.Perm.symm List.Perm.trans p₁ p₂
    (fun x hx => (i₂ x).1 ((i₁ x).2 ⟨x, hx, .refl _⟩))
    (fun y hy => by
      obtain ⟨x, hx, h⟩ := (i₁ y).1 ((i₂ y).2 ⟨y, hy, .refl _⟩)
      exact ⟨x, hx, h.symm⟩)

/-! ## Geometry: each square has exactly one "canonical" description

Describe a square by a corner `p` and side `v = (a, b)` with `a > 0` and `b ≥ 0`. Each square has
exactly one such description: walking round it, exactly one of its four sides points that way. -/

def Canon (v : Point) : Prop := 0 < v.1 ∧ 0 ≤ v.2

/-- Starting one corner further round gives the same square. -/
theorem corners_rotate (x y a b : Int) : (corners (x + a, y + b) (-b, a)).Perm (corners (x, y) (a, b)) := by
  have : corners (x + a, y + b) (-b, a) = [(x + a, y + b), (x + a - b, y + b + a), (x - b, y + a)] ++ [(x, y)] := by
    simp only [corners, List.cons_append, List.nil_append, List.cons.injEq, Prod.mk.injEq, and_true, true_and]
    omega
  rw [this]
  exact List.perm_append_singleton _ _

/-- Every square has a canonical description. -/
theorem exists_canon (p v : Point) (hv : v ≠ (0, 0)) :
    ∃ p' v', Canon v' ∧ (corners p' v').Perm (corners p v) := by
  obtain ⟨x, y⟩ := p
  obtain ⟨a, b⟩ := v
  have r1 := corners_rotate x y a b
  have r2 := corners_rotate (x + a) (y + b) (-b) a
  have r3 := corners_rotate (x + a + -b) (y + b + a) (-a) (-b)
  simp only [ne_eq, Prod.mk.injEq] at hv
  by_cases h0 : 0 < a ∧ 0 ≤ b
  · exact ⟨(x, y), (a, b), h0, .refl _⟩
  by_cases h1 : 0 ≤ a ∧ b < 0
  · exact ⟨_, _, by unfold Canon; simp; omega, r1⟩
  by_cases h2 : a < 0 ∧ b ≤ 0
  · exact ⟨_, _, by unfold Canon; simp; omega, r2.trans r1⟩
  · exact ⟨_, _, by unfold Canon; simp; omega, (r3.trans r2).trans r1⟩

/-- ...and only one. -/
theorem canon_unique {p v p' v' : Point} (hv : Canon v) (hv' : Canon v')
    (h : (corners p v).Perm (corners p' v')) : p = p' ∧ v = v' := by
  obtain ⟨x, y⟩ := p; obtain ⟨a, b⟩ := v; obtain ⟨x', y'⟩ := p'; obtain ⟨a', b'⟩ := v'
  obtain ⟨ha, hb⟩ := hv; obtain ⟨ha', hb'⟩ := hv'
  simp only at ha hb ha' hb'
  have m : ∀ q, q ∈ corners (x', y') (a', b') → q ∈ corners (x, y) (a, b) := fun q => h.mem_iff.2
  have m' : ∀ q, q ∈ corners (x, y) (a, b) → q ∈ corners (x', y') (a', b') := fun q => h.mem_iff.1
  have h1 := m (x', y') (by simp [corners])
  have h2 := m' (x, y) (by simp [corners])
  have h3 := m (x' + a', y' + b') (by simp [corners])
  have h4 := m (x' - b', y' + a') (by simp [corners])
  simp only [corners, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1 h2 h3 h4
  simp only [Prod.mk.injEq]
  omega

/-! ## The algorithm

Try every ordered pair of trees `p, q`. Keep it when `v = q - p` is canonical and the other two
corners are trees. Each square is found once, from its canonical description. -/

/-- The canonical descriptions `(p, v)` of all squares, given a list of all the trees. -/
def descs (t : Map) (trees : List Point) : List (Point × Point) :=
  trees.flatMap fun p => trees.filterMap fun q =>
    if 0 < q.1 - p.1 && 0 ≤ q.2 - p.2 &&
        t (q.1 - (q.2 - p.2), q.2 + (q.1 - p.1)) && t (p.1 - (q.2 - p.2), p.2 + (q.1 - p.1))
    then some (p, (q.1 - p.1, q.2 - p.2)) else none

def count (t : Map) (trees : List Point) : Nat := (descs t trees).length

/-! ## The proof -/

theorem nodup_flatMap_of_key {α β} {l : List α} {f : α → List β} (key : β → α) (hl : l.Nodup)
    (hf : ∀ a ∈ l, (f a).Nodup) (hk : ∀ a, ∀ b ∈ f a, key b = a) : (l.flatMap f).Nodup :=
  List.pairwise_flatMap.2 ⟨hf, hl.imp fun hne x hx y hy hxy => hne (by rw [← hk _ x hx, hxy, hk _ y hy])⟩

theorem nodup_filterMap_of_inj {α β} {l : List α} {f : α → Option β} (hl : l.Nodup)
    (hi : ∀ a a' b, f a = some b → f a' = some b → a = a') : (l.filterMap f).Nodup :=
  List.pairwise_filterMap.2 (hl.imp fun hne _ hb _ hb' e => hne (hi _ _ _ hb (e ▸ hb')))

theorem mem_descs {t : Map} {trees : List Point} (hm : ∀ p, p ∈ trees ↔ t p = true) (p v : Point) :
    (p, v) ∈ descs t trees ↔ Canon v ∧ ∀ q ∈ corners p v, t q = true := by
  obtain ⟨x, y⟩ := p; obtain ⟨a, b⟩ := v
  simp only [descs, corners, Canon, List.mem_flatMap, List.mem_filterMap, Option.ite_none_right_eq_some,
    Option.some.injEq, Prod.mk.injEq, Bool.and_eq_true, decide_eq_true_eq, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, hm]
  constructor
  · rintro ⟨⟨x, y⟩, hp, ⟨x', y'⟩, hq, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, ⟨rfl, rfl⟩, rfl, rfl⟩
    simp only at *
    refine ⟨⟨h1, h2⟩, hp, ?_, ?_, ?_⟩
    · have e : (x + (x' - x), y + (y' - y)) = (x', y') := by simp only [Prod.mk.injEq]; omega
      rw [e]; exact hq
    · have e : (x + (x' - x) - (y' - y), y + (y' - y) + (x' - x)) = (x' - (y' - y), y' + (x' - x)) := by
        simp only [Prod.mk.injEq]; omega
      rw [e]; exact h3
    · exact h4
  · rintro ⟨⟨ha, hb⟩, h0, h1, h2, h3⟩
    refine ⟨(x, y), h0, (x + a, y + b), h1, ?_⟩
    have ea : x + a - x = a := by omega
    have eb : y + b - y = b := by omega
    simp only [ea, eb]
    exact ⟨⟨⟨⟨ha, hb⟩, h2⟩, h3⟩, by simp⟩

theorem nodup_descs (t : Map) {trees : List Point} (hn : trees.Nodup) : (descs t trees).Nodup := by
  refine nodup_flatMap_of_key Prod.fst hn (fun p _ => nodup_filterMap_of_inj hn ?_) ?_
  · intro q q' d hq hq'
    split at hq <;> split at hq' <;> simp only [Option.some.injEq, reduceCtorEq] at hq hq'
    subst hq
    simp only [Prod.mk.injEq] at hq'
    obtain ⟨-, e1, e2⟩ := hq'
    exact Prod.ext (by omega) (by omega)
  · intro p d hd
    simp only [List.mem_filterMap] at hd
    obtain ⟨q, -, hq⟩ := hd
    split at hq <;> simp only [Option.some.injEq, reduceCtorEq] at hq
    subst hq; rfl

/-- **Main theorem.** Given a list of exactly the trees, without repeats, `count` is the number of squares. -/
theorem count_correct {t : Map} {trees : List Point} (hn : trees.Nodup)
    (hm : ∀ p, p ∈ trees ↔ t p = true) : IsCount t (count t trees) := by
  refine ⟨(descs t trees).map fun d => corners d.1 d.2, fun S => ?_, ?_, List.length_map _⟩
  · constructor
    · rintro ⟨htree, p, v, hv, hS⟩
      obtain ⟨p', v', hc, hp⟩ := exists_canon p v hv
      have hS' := hS.trans hp.symm
      exact ⟨corners p' v', List.mem_map.2 ⟨(p', v'),
        (mem_descs hm p' v').2 ⟨hc, fun q hq => htree q (hS'.mem_iff.2 hq)⟩, rfl⟩, hS'⟩
    · rintro ⟨_, hT, hS⟩
      obtain ⟨⟨p, v⟩, hd, rfl⟩ := List.mem_map.1 hT
      obtain ⟨hc, htree⟩ := (mem_descs hm p v).1 hd
      refine ⟨fun q hq => htree q (hS.mem_iff.1 hq), p, v, ?_, hS⟩
      intro e; rw [e] at hc; exact absurd hc.1 (by decide)
  · refine List.pairwise_map.2 ((nodup_descs t hn).imp_of_mem fun {d d'} hd hd' hne hP => hne ?_)
    have c := ((mem_descs hm _ _).1 hd).1
    have c' := ((mem_descs hm _ _).1 hd').1
    obtain ⟨e1, e2⟩ := canon_unique c c' hP
    exact Prod.ext e1 e2

/-! ## Running it on the puzzle text -/

def width (g : Array (Array Char)) (r : Nat) : Nat := (g[r]?.map (·.size)).getD 0

/-- All the trees on the map, row by row. -/
def treesOf (g : Array (Array Char)) : List Point :=
  (List.range g.size).flatMap fun r => (List.range (width g r)).filterMap fun (c : Nat) =>
    if ofLines g ((r : Int), (c : Int)) then some ((r : Int), (c : Int)) else none

theorem mem_treesOf (g : Array (Array Char)) (p : Point) : p ∈ treesOf g ↔ ofLines g p = true := by
  obtain ⟨r, c⟩ := p
  simp only [treesOf, List.mem_flatMap, List.mem_range, List.mem_filterMap,
    Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq]
  constructor
  · rintro ⟨r, -, c, -, h, rfl, rfl⟩; exact h
  · intro h
    have hnn : 0 ≤ r ∧ 0 ≤ c :=
      Classical.byContradiction fun hn => by simp [ofLines, hn] at h
    have h' := h
    simp only [ofLines, hnn, and_self, ite_true, beq_iff_eq] at h'
    have hr : r.toNat < g.size := Nat.lt_of_not_le fun hr => by simp [hr] at h'
    have hc : c.toNat < width g r.toNat := by
      simp only [width, hr, getElem?_pos, Option.map_some, Option.getD_some]
      exact Nat.lt_of_not_le fun hc => by simp [hr, hc] at h'
    refine ⟨r.toNat, hr, c.toNat, hc, ?_, by omega, by omega⟩
    have e1 : ((r.toNat : Nat) : Int) = r := by omega
    have e2 : ((c.toNat : Nat) : Int) = c := by omega
    rw [e1, e2]; exact h

theorem nodup_treesOf (g : Array (Array Char)) : (treesOf g).Nodup := by
  refine nodup_flatMap_of_key (fun p => p.1.toNat) List.nodup_range
    (fun r _ => nodup_filterMap_of_inj List.nodup_range ?_) ?_
  · intro c c' d h h'
    split at h <;> split at h' <;> simp only [Option.some.injEq, reduceCtorEq] at h h'
    subst h; simp only [Prod.mk.injEq] at h'; omega
  · intro r d hd
    simp only [List.mem_filterMap] at hd
    obtain ⟨c, -, h⟩ := hd
    split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
    subst h; simp

/-- The answer for a map, together with the proof that it is the number of squares. -/
def solve (g : Array (Array Char)) : {n // IsCount (ofLines g) n} :=
  ⟨count (ofLines g) (treesOf g), count_correct (nodup_treesOf g) (mem_treesOf g)⟩

def parse (s : String) : Array (Array Char) :=
  ((s.splitOn "\n").filter (· ≠ "")).toArray.map (·.toList.toArray)

-- The examples from the puzzle text.
#guard (solve (parse "#...#\n.....\n.....\n.....\n#...#")).val == 1
#guard (solve (parse ".#...\n....#\n.....\n#....\n...#.")).val == 1
#guard (solve (parse "..#..\n.....\n#...#\n.....\n..#..")).val == 1
#guard (solve (parse "....#..\n.......\n#......\n.......\n......#\n.......\n..#....")).val == 1
#guard (solve (parse "#..#..#\n.......\n.......\n#..#..#\n.......\n.......\n#..#..#")).val == 6
#guard (solve (parse "..#....\n....#..\n.#....#\n...#...\n#....#.\n..#....\n....#..")).val == 6
#guard (solve (parse "#.###\n.##.#\n##.##\n.#.#.\n.##.#")).val == 5
#guard (solve (parse "#######\n#######\n#######\n#######\n#######\n#######\n#######")).val == 196

def main : IO Unit := do
  IO.println (solve (parse (← IO.FS.readFile "3.txt"))).val
