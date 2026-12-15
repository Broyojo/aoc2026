/-! General facts about lists that core Lean doesn't state in this form. -/

namespace Aoc

/-- A `flatMap` has no repeats if the outer list has none, each piece has none, and every
element of piece `a` remembers `a` (through `key`), so pieces can't overlap. -/
theorem nodup_flatMap_of_key {α β} {l : List α} {f : α → List β} (key : β → α) (hl : l.Nodup)
    (hf : ∀ a ∈ l, (f a).Nodup) (hk : ∀ a, ∀ b ∈ f a, key b = a) : (l.flatMap f).Nodup :=
  List.pairwise_flatMap.2 ⟨hf, hl.imp fun hne x hx y hy hxy => hne (by rw [← hk _ x hx, hxy, hk _ y hy])⟩

/-- A `filterMap` has no repeats if the list has none and different inputs never give the same output. -/
theorem nodup_filterMap_of_inj {α β} {l : List α} {f : α → Option β} (hl : l.Nodup)
    (hi : ∀ a a' b, f a = some b → f a' = some b → a = a') : (l.filterMap f).Nodup :=
  List.pairwise_filterMap.2 (hl.imp fun hne _ hb _ hb' e => hne (hi _ _ _ hb (e ▸ hb')))


/-- `l` without repeats. -/
def dedup : List Nat → List Nat
  | [] => []
  | x :: xs => if x ∈ dedup xs then dedup xs else x :: dedup xs

theorem dedup_spec (l : List Nat) : (dedup l).Nodup ∧ ∀ x, x ∈ dedup l ↔ x ∈ l := by
  induction l <;> grind [dedup]

/-! # Counting

"How many X are there?": a list `L` names every X once, so the answer is its length.
`R` says when two descriptions are the same X (for example two orderings of one set of points). -/

/-- `n` is the number of `x` with `P x`, where `x` and `y` with `R x y` count as the same thing
(for example two orderings of the same set of points): some list `L` names every such `x`
(up to `R`), never names the same thing twice, and has length `n`. -/
def CountUpTo {α} (R : α → α → Prop) (P : α → Prop) (n : Nat) : Prop :=
  ∃ L : List α, (∀ x, P x ↔ ∃ y ∈ L, R x y) ∧ L.Pairwise (fun a b => ¬ R a b) ∧ L.length = n

/-- A list of `(a, x)` pairs where every `x` is `f a` and different `a` never give the same
thing up to `R`: counting the `a`s counts the things. Handy when each thing has one
canonical description. -/
theorem CountUpTo.of_canon {α β} {R : α → α → Prop} {P : α → Prop}
    (D : List β) (f : β → α) (hD : D.Nodup)
    (sound : ∀ d ∈ D, P (f d))
    (complete : ∀ x, P x → ∃ d ∈ D, R x (f d))
    (inj : ∀ d ∈ D, ∀ d' ∈ D, R (f d) (f d') → d = d')
    (closed : ∀ x y, R x y → P y → P x) :
    CountUpTo R P D.length :=
  ⟨D.map f, fun x => by grind, List.pairwise_map.2 (hD.imp_of_mem fun hd hd' hne h => hne (inj _ hd _ hd' h)), List.length_map _⟩

/-- The number is well defined: any two counts agree. -/
theorem CountUpTo.unique {α} {R : α → α → Prop} (hR : Equivalence R) {P : α → Prop} {n m : Nat}
    (h₁ : CountUpTo R P n) (h₂ : CountUpTo R P m) : n = m := by
  have le {n m} : CountUpTo R P n → CountUpTo R P m → n ≤ m := by
    rintro ⟨L₁, i₁, p₁, rfl⟩ ⟨L₂, i₂, -, rfl⟩
    obtain ⟨g, hg⟩ := Classical.axiomOfChoice (r := fun x y => x ∈ L₁ → y ∈ L₂ ∧ R x y) fun x => (Classical.em (x ∈ L₁)).elim
      (fun hx => (i₂ x).1 ((i₁ x).2 ⟨x, hx, hR.refl _⟩) |>.imp fun _ h _ => h) fun hx => ⟨x, (absurd · hx)⟩
    simpa using List.Nodup.length_le_of_subset (l₁ := L₁.map g) (List.pairwise_map.2 (p₁.imp_of_mem fun ha hb hne (e : g _ = g _) =>
      hne (hR.trans (hg _ ha).2 (e ▸ hR.symm (hg _ hb).2)))) (List.forall_mem_map.2 fun x hx => (hg x hx).1)
  exact Nat.le_antisymm (le h₁ h₂) (le h₂ h₁)

/-! # Character grids (maps in the puzzle input) -/

/-- A map from the puzzle input: rows of characters. Rows may differ in length. -/
structure Grid where
  rows : Array (Array Char)

namespace Grid

/-- One row per non-empty line. -/
def parse (s : String) : Grid :=
  ⟨((s.splitOn "\n").filter (· ≠ "")).toArray.map (·.toList.toArray)⟩

/-- The character at row `r`, column `c`, or `none` off the map. -/
def get? (g : Grid) (r c : Nat) : Option Char := g.rows[r]?.bind (·[c]?)

/-- The same with integer coordinates; negative ones are off the map. -/
def getI? (g : Grid) (p : Int × Int) : Option Char :=
  if 0 ≤ p.1 ∧ 0 ≤ p.2 then g.get? p.1.toNat p.2.toNat else none

/-- Every position whose character satisfies `f`, row by row, as `(row, column)`. -/
def cells (g : Grid) (f : Char → Bool) : List (Int × Int) :=
  (List.range g.rows.size).flatMap fun r => (List.range ((g.rows[r]?.map (·.size)).getD 0)).filterMap fun (c : Nat) =>
    if (g.get? r c).any f then some ((r : Int), (c : Int)) else none

theorem mem_cells (g : Grid) (f : Char → Bool) (p : Int × Int) :
    p ∈ g.cells f ↔ (g.getI? p).any f = true := by
  simp only [cells, getI?, get?, List.mem_flatMap, List.mem_range, List.mem_filterMap]
  refine ⟨by grind, fun h => ⟨p.1.toNat, ?_, p.2.toNat, ?_⟩⟩ <;> split at h <;> simp_all <;> grind

theorem nodup_cells (g : Grid) (f : Char → Bool) : (g.cells f).Nodup :=
  nodup_flatMap_of_key (·.1.toNat) List.nodup_range (fun _ _ => nodup_filterMap_of_inj List.nodup_range (by grind)) (by grind)

end Grid

end Aoc
