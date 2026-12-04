/-! Day 2. Waypoint `p` has colour `p % 6` (0..5 = r o y g b v); the robot starts at 0.
Spec: `parse`, `Next`, `Walk`, `Greedy`, and the types of `solve1`, `solve2`. -/

/-- The program: each colour letter as its number 0..5 (other characters, like newlines, skipped). -/
def parse (s : String) : List Nat := s.toList.filterMap fun ch => "roygbv".toList.idxOf? ch

/-- From waypoint `p`, the very next waypoint of colour `c` is `d` steps ahead. -/
def Next (p c d : Nat) : Prop := 0 < d ∧ (p + d) % 6 = c ∧ ∀ e, 0 < e → e < d → (p + e) % 6 ≠ c

/-- Part 1: running the program `cs` from `p` travels `n` in total. -/
inductive Walk : Nat → List Nat → Nat → Prop
  | nil (p) : Walk p [] 0
  | cons {p c d n cs} : Next p c d → Walk (p + d) cs n → Walk p (c :: cs) (d + n)

/-- Part 2: from `p` with instructions `l` unused, always running one that moves furthest,
the robot travels `n` in total. -/
inductive Greedy : Nat → List Nat → Nat → Prop
  | nil (p) : Greedy p [] 0
  | cons {p c d n l} : c ∈ l → Next p c d → (∀ x ∈ l, ∀ e, Next p x e → e ≤ d) →
      Greedy (p + d) (l.erase c) n → Greedy p l (d + n)

def step (p c : Nat) : Nat := (c + 5 - p % 6) % 6 + 1

theorem step_next (p c) (hc : c < 6) : Next p c (step p c) := by
  unfold Next step; exact ⟨by omega, by omega, fun _ _ _ => by omega⟩

theorem next_unique {p c d d'} (h : Next p c d) (h' : Next p c d') : d = d' := by
  have := h.2.2 d' h'.1; have := h'.2.2 d h.1; have := h.2.1; have := h'.2.1; omega

/-! Part 1 -/

def dist (p : Nat) : List Nat → Nat
  | [] => 0
  | c :: cs => step p c + dist (p + step p c) cs

theorem walk_correct (p) (cs : List Nat) (h : ∀ c ∈ cs, c < 6) :
    Walk p cs (dist p cs) ∧ ∀ n, Walk p cs n → n = dist p cs := by
  induction cs generalizing p with
  | nil => exact ⟨.nil p, fun _ w => by cases w; rfl⟩
  | cons c cs ih =>
    have s := step_next p c (h c (by simp))
    have ih := ih (p + step p c) (fun x hx => h x (by simp [hx]))
    refine ⟨.cons s ih.1, fun _ w => ?_⟩
    cases w with | cons hn w => have := next_unique hn s; subst this; rw [ih.2 _ w]; rfl

/-! Part 2 -/

/-- The element of `l` with the largest `f`. -/
def best (f : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => if xs = [] ∨ f (best f xs) < f x then x else best f xs

theorem best_spec (f : Nat → Nat) : ∀ l, l ≠ [] → best f l ∈ l ∧ ∀ y ∈ l, f y ≤ f (best f l)
  | [], h => absurd rfl h
  | x :: xs, _ => by
    by_cases e : xs = []
    · subst e; simp [best]
    · have := best_spec f xs e; unfold best; split <;> grind

def go : Nat → Nat → List Nat → Nat
  | 0, _, _ => 0
  | k + 1, p, l => if l = [] then 0 else
      let c := best (step p) l; step p c + go k (p + step p c) (l.erase c)

theorem go_greedy : ∀ k p (l : List Nat), l.length ≤ k → (∀ c ∈ l, c < 6) → Greedy p l (go k p l)
  | 0, p, l, hl, _ => by
    have : l = [] := List.length_eq_zero_iff.1 (by omega)
    subst this; exact .nil p
  | k + 1, p, l, hl, h6 => by
    unfold go; split
    · subst_vars; exact .nil p
    · have ⟨hm, hmax⟩ := best_spec (step p) l ‹_›
      refine .cons hm (step_next p _ (h6 _ hm)) (fun x hx e he => ?_) (go_greedy k _ _ ?_ ?_)
      · rw [next_unique he (step_next p x (h6 x hx))]; exact hmax x hx
      · rw [List.length_erase_of_mem hm]; omega
      · exact fun c hc => h6 c (List.mem_of_mem_erase hc)

theorem greedy_unique {p n m l} (h : Greedy p l n) (h' : Greedy p l m) : n = m := by
  induction h generalizing m with
  | nil => cases h' with | nil => rfl | cons hc => simp at hc
  | cons hc hn hmax _ ih =>
    cases h' with
    | nil => simp at hc
    | cons hc' hn' hmax' hrest =>
      have hd := Nat.le_antisymm (hmax' _ hc _ hn) (hmax _ hc' _ hn'); subst hd
      have e := hn'.2.1.symm.trans hn.2.1; subst e; rw [ih hrest]

def greedy (l : List Nat) : Nat := go l.length 0 l

/-- `greedy l` is the distance of a greedy run, and of every greedy run. -/
theorem greedy_correct (l : List Nat) (h : ∀ c ∈ l, c < 6) :
    Greedy 0 l (greedy l) ∧ ∀ n, Greedy 0 l n → n = greedy l :=
  have g := go_greedy _ 0 l (Nat.le_refl _) h; ⟨g, fun _ hn => greedy_unique hn g⟩

example : dist 0 (parse "obbvb") = 16 := by decide
example : dist 0 (parse "roygbv") = 11 := by decide
example : dist 0 (parse "vbgyor") = 30 := by decide
example : dist 0 (parse "vvvvvv") = 35 := by decide
example : greedy (parse "rybryb") = 32 := by decide
example : greedy (parse "vrvbvg") = 33 := by decide
example : greedy (parse "groovyyoyo") = 55 := by decide
example : greedy (parse "roygbvroygbvroygbv") = 103 := by decide

theorem parse_lt (s : String) : ∀ c ∈ parse s, c < 6 := fun c hc => by
  obtain ⟨_, _, h⟩ := List.mem_filterMap.1 hc; simpa using (List.idxOf?_eq_some_iff.1 h).1

/-- The distance the program travels, with the proof (part 1). -/
def solve1 (s : String) : {n // Walk 0 (parse s) n ∧ ∀ m, Walk 0 (parse s) m → m = n} :=
  ⟨_, walk_correct 0 _ (parse_lt s)⟩

/-- The distance of the greedy rearrangement (every greedy run gives it), with the proof (part 2). -/
def solve2 (s : String) : {n // Greedy 0 (parse s) n ∧ ∀ m, Greedy 0 (parse s) m → m = n} :=
  ⟨_, greedy_correct _ (parse_lt s)⟩

def main : IO Unit := do
  let s ← IO.FS.readFile "day2/2.txt"
  IO.println s!"{(solve1 s).val} {(solve2 s).val}"
