/-! Day 8: grow a string from a seed; read the password from it.
Part 2 moves the start forward by 10^14. Spec: `parse`, `step`, `ext`, `IsPassword`, and the type of `solve`. -/

/-- Step `n`: copy the `n` letters starting at the `n`th, reversed, to the end. -/
def step (s : List Char) (n : Nat) : List Char := s ++ ((s.drop (n - 1)).take n).reverse

/-- The string after `n` steps. -/
def ext (seed : List Char) : Nat → List Char
  | 0 => seed
  | n + 1 => step (ext seed n) (n + 1)

/-- `w` is the `len` letters from the `st`th, once the string is long enough to hold them. -/
def IsPassword (seed : List Char) (st len : Nat) (w : List Char) : Prop :=
  ∃ n, st - 1 + len ≤ (ext seed n).length ∧ ((ext seed n).drop (st - 1)).take len = w

/-- The input: seed, start, length. -/
def parse (s : String) : List Char × Nat × Nat :=
  let v := fun k => (((s.splitOn "\n").find? (·.startsWith k)).getD "").drop k.length |>.trimAscii |>.toString
  ((v "Seed:").toList, (v "Password start:").toNat!, (v "Password length:").toNat!)

/-! Steps only append, so every long-enough string gives the same password. -/

theorem ext_prefix (seed) {n m} (h : n ≤ m) : ext seed n <+: ext seed m := by
  induction h <;> grind [_root_.ext, step, List.prefix_append, List.IsPrefix.trans]

theorem IsPassword.unique {seed st len w w'} (h : IsPassword seed st len w) (h' : IsPassword seed st len w') :
    w = w' := by
  obtain ⟨n, hn, rfl⟩ := h; obtain ⟨m, hm, rfl⟩ := h'
  rcases Nat.le_total n m with h | h <;> obtain ⟨t, e⟩ := ext_prefix seed h <;> grind

/-! A nonempty seed grows by at least one letter per step. -/

theorem len_succ (seed n) : (ext seed (n + 1)).length = (ext seed n).length + min (n + 1) ((ext seed n).length - n) := by
  simp [ext, step]

theorem grow {seed} (hs : seed ≠ []) (n) : n < (ext seed n).length := by
  induction n <;> grind [len_succ, _root_.ext, List.length_pos_iff]

/-! Letters one at a time: each appended letter is a copy of an earlier one. -/

/-- The letter at (0-based) `p`, once the string reaches it. -/
def Letter (seed : List Char) (p : Nat) (c : Char) : Prop := ∃ n, (ext seed n)[p]? = some c

theorem letter_eq {seed p c c' n} (h : Letter seed p c) (h' : (ext seed n)[p]? = some c') : c = c' := by
  obtain ⟨m, hm⟩ := h
  rcases Nat.le_total m n with h | h <;> obtain ⟨t, e⟩ := ext_prefix seed h <;> grind [List.getElem?_append_left]

theorem step_get {seed n p} (h1 : (ext seed n).length ≤ p) (h2 : p < (ext seed (n + 1)).length) :
    (ext seed (n + 1))[p]? = (ext seed n)[n + min (n + 1) ((ext seed n).length - n) - 1 - (p - (ext seed n).length)]? := by
  have := len_succ seed n; simp only [ext, step] at *
  rw [List.getElem?_append_right h1, List.getElem?_reverse (by simp; omega), List.getElem?_take_of_lt (by simp; omega),
    List.getElem?_drop]; congr 1; simp; omega

/-- The step whose copy covers `p`, with the length before it. -/
def find {seed : List Char} (hs : seed ≠ []) (p n L : Nat) (hL : L = (ext seed n).length) (hp : L ≤ p) :
    Σ' n L, L = (ext seed n).length ∧ L ≤ p ∧ p < (ext seed (n + 1)).length :=
  if h : p < L + min (n + 1) (L - n) then ⟨n, L, hL, hp, by rw [len_succ, ← hL]; omega⟩
  else find hs p (n + 1) (L + min (n + 1) (L - n)) (by rw [len_succ, hL]) (by omega)
termination_by p - L
decreasing_by have := grow hs n; omega

def letter {seed : List Char} (hs : seed ≠ []) (p : Nat) : {c // Letter seed p c} :=
  if h : p < seed.length then ⟨seed[p], 0, by simp [ext, h]⟩ else
  let ⟨n, L, hL, h1, h2⟩ := find hs p 0 seed.length rfl (by omega)
  have := len_succ seed n
  have : n + min (n + 1) (L - n) - 1 - (p - L) < p := by omega
  let ⟨c, hc⟩ := letter hs (n + min (n + 1) (L - n) - 1 - (p - L))
  ⟨c, n + 1, by subst hL; rw [step_get h1 h2]; have := fun c' => @letter_eq seed _ c c' n hc; grind⟩
termination_by p

/-- The password with its proof, or a proof that the string never gets long enough (only from an empty seed). -/
def solve (seed : List Char) (st len : Nat) : PSum {w // IsPassword seed st len w} (∀ w, ¬ IsPassword seed st len w) :=
  if hs : seed = [] then
    have e n : ext seed n = [] := by subst hs; induction n <;> simp_all [ext, step]
    if h : st - 1 + len = 0 then .inl ⟨[], 0, by simp [e, h]⟩ else .inr fun _ ⟨n, hn, _⟩ => by simp [e] at hn; omega
  else
  have := grow hs (st - 1 + len)
  .inl ⟨(List.range len).map fun i => (letter hs (st - 1 + i)).1, st - 1 + len, by omega, List.ext_getElem? fun i => by
    have := fun c' => letter_eq (n := st - 1 + len) (c' := c') (letter hs (st - 1 + i)).2; grind⟩

def answer (s : String) (shift : Nat) : String :=
  let (seed, st, len) := parse s
  match solve seed (st + shift) len with
  | .inl ⟨w, _⟩ => String.ofList w
  | .inr _ => "none"

def ex := "Seed: abcde\nPassword start: 60\nPassword length: 8"
#guard answer ex 0 == "dceacbed"
#guard answer ex 100000000000000 == "edebcaac"

def main : IO Unit := do
  let s ← IO.FS.readFile "day8/8.txt"
  IO.println s!"{answer s 0} {answer s 100000000000000}"
