/-- From waypoint `p`, the very next waypoint of color `c` is `d` steps ahead. -/
def Next (p c d : Nat) : Prop :=
  0 < d ∧ (p + d) % 6 = c ∧ ∀ e, 0 < e → e < d → (p + e) % 6 ≠ c

/-- `Greedy p l n`: starting at waypoint `p` with instructions `l` still unused, always taking
an instruction that moves the robot furthest, the total distance travelled is `n`. -/
inductive Greedy : Nat → List Nat → Nat → Prop
  | nil (p : Nat) : Greedy p [] 0
  | cons {p c d n : Nat} {l : List Nat} : c ∈ l → Next p c d →
      (∀ x ∈ l, ∀ e, Next p x e → e ≤ d) → Greedy (p + d) (l.erase c) n → Greedy p l (d + n)

def step (p c : Nat) : Nat := (c + 5 - p % 6) % 6 + 1

/-- The element of the list with the largest `f` (0 for the empty list). -/
def best (f : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => if xs = [] ∨ f (best f xs) < f x then x else best f xs

def go : Nat → Nat → List Nat → Nat
  | 0, _, _ => 0
  | k + 1, p, l =>
    if l = [] then 0 else
      let c := best (step p) l
      step p c + go k (p + step p c) (l.erase c)

def greedy (l : List Nat) : Nat := go l.length 0 l

theorem step_next (p c : Nat) (hc : c < 6) : Next p c (step p c) := by
  unfold Next step
  refine ⟨by omega, by omega, ?_⟩
  intro e h1 h2
  omega

theorem next_unique {p c d d' : Nat} (h : Next p c d) (h' : Next p c d') : d = d' := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨h1', h2', h3'⟩ := h'
  have := h3 d' h1'
  have := h3' d h1
  omega

theorem best_mem (f : Nat → Nat) : ∀ l : List Nat, l ≠ [] → best f l ∈ l := by
  intro l
  induction l with
  | nil => intro h; exact absurd rfl h
  | cons x xs ih =>
    intro _
    simp only [best]
    split
    · simp
    · next h => exact List.mem_cons_of_mem _ (ih (fun e => h (Or.inl e)))

theorem best_max (f : Nat → Nat) : ∀ l : List Nat, ∀ y ∈ l, f y ≤ f (best f l) := by
  intro l
  induction l with
  | nil => intro y hy; simp at hy
  | cons x xs ih =>
    intro y hy
    rw [List.mem_cons] at hy
    simp only [best]
    split
    · next h =>
      rcases hy with hy | hy
      · rw [hy]; exact Nat.le_refl _
      · rcases h with h | h
        · rw [h] at hy; simp at hy
        · have := ih y hy
          omega
    · next h =>
      rcases hy with hy | hy
      · rw [hy]
        have : ¬ f (best f xs) < f x := fun e => h (Or.inr e)
        omega
      · exact ih y hy

/-- The program computes a greedy run. -/
theorem go_greedy : ∀ (k p : Nat) (l : List Nat), l.length ≤ k → (∀ c ∈ l, c < 6) →
    Greedy p l (go k p l) := by
  intro k
  induction k with
  | zero =>
    intro p l hl _
    have : l = [] := List.length_eq_zero_iff.mp (by omega)
    subst this
    exact Greedy.nil p
  | succ k ih =>
    intro p l hl h6
    simp only [go]
    split
    · next h => subst h; exact Greedy.nil p
    · next h =>
      have hm := best_mem (step p) l h
      refine Greedy.cons hm (step_next p _ (h6 _ hm)) ?_ (ih _ _ ?_ ?_)
      · intro x hx e he
        rw [next_unique he (step_next p x (h6 x hx))]
        exact best_max (step p) l x hx
      · rw [List.length_erase_of_mem hm]; omega
      · exact fun c hc => h6 c (List.mem_of_mem_erase hc)

/-- Every greedy run travels the same total distance. -/
theorem greedy_unique {p n m : Nat} {l : List Nat} (h : Greedy p l n) (h' : Greedy p l m) :
    n = m := by
  induction h generalizing m with
  | nil p => cases h' with
    | nil => rfl
    | cons hc _ _ _ => simp at hc
  | @cons p c d n l hc hn hmax _ ih =>
    cases h' with
    | nil => simp at hc
    | @cons _ c' d' n' _ hc' hn' hmax' hrest =>
      have hd : d = d' := Nat.le_antisymm (hmax' c hc d hn) (hmax c' hc' d' hn')
      subst hd
      have hcc : c = c' := by rw [← hn.2.1, ← hn'.2.1]
      subst hcc
      rw [ih hrest]

/-- The answer: `greedy l` is the distance of a greedy run, and of every greedy run. -/
theorem greedy_correct (l : List Nat) (h : ∀ c ∈ l, c < 6) :
    Greedy 0 l (greedy l) ∧ ∀ n, Greedy 0 l n → n = greedy l :=
  ⟨go_greedy _ 0 l (Nat.le_refl _) h, fun _ hn => greedy_unique hn (go_greedy _ 0 l (Nat.le_refl _) h)⟩

def parse (s : String) : List Nat := s.toList.filterMap fun ch => "roygbv".toList.idxOf? ch

example : greedy (parse "rybryb") = 32 := by decide
example : greedy (parse "vrvbvg") = 33 := by decide
example : greedy (parse "groovyyoyo") = 55 := by decide
example : greedy (parse "roygbvroygbvroygbv") = 103 := by decide

def main (args : List String) : IO Unit := do
  IO.println (greedy (parse (← IO.FS.readFile (args.getD 0 "2.txt"))))
