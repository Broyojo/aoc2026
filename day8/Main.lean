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

theorem ext_prefix (seed n) : ∀ k, ext seed n <+: ext seed (n + k)
  | 0 => List.prefix_refl _
  | k + 1 => (ext_prefix seed n k).trans (List.prefix_append _ _)

theorem slice_prefix {l l' : List Char} (h : l <+: l') {i k} (hk : i + k ≤ l.length) :
    (l'.drop i).take k = (l.drop i).take k := by
  obtain ⟨t, rfl⟩ := h
  rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]

theorem IsPassword.unique {seed st len w w'} (h : IsPassword seed st len w) (h' : IsPassword seed st len w') :
    w = w' := by
  obtain ⟨n, hn, rfl⟩ := h; obtain ⟨m, hm, rfl⟩ := h'
  rcases Nat.le_total n m with e | e
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le e; exact (slice_prefix (ext_prefix _ _ _) hn).symm
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le e; exact slice_prefix (ext_prefix _ _ _) hm

/-! If the string ever stops growing, it never grows again. -/

theorem len_succ (seed n) : (ext seed (n + 1)).length = (ext seed n).length + min (n + 1) ((ext seed n).length - n) := by
  simp [ext, step]

theorem stall {seed n} (h : (ext seed n).length ≤ n) : ∀ k, (ext seed (n + k)).length = (ext seed n).length
  | 0 => rfl
  | k + 1 => by have := stall h k; rw [← Nat.add_assoc, len_succ, this]; omega

theorem stuck {seed n} (h : (ext seed n).length ≤ n) (m) : (ext seed m).length ≤ (ext seed n).length := by
  rcases Nat.le_total m n with e | e <;> obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le e
  · exact (ext_prefix seed m k).length_le
  · rw [stall h]; exact Nat.le_refl _

/-! Letters one at a time: each appended letter is a copy of an earlier one. -/

/-- The letter at (0-based) `p`, once the string reaches it. -/
def Letter (seed : List Char) (p : Nat) (c : Char) : Prop := ∃ n, (ext seed n)[p]? = some c

theorem letter_eq {seed p c c' n} (h : Letter seed p c) (h' : (ext seed n)[p]? = some c') : c = c' := by
  obtain ⟨m, hm⟩ := h
  have get : ∀ {l l' : List Char} {c}, l <+: l' → l[p]? = some c → l'[p]? = some c := fun ⟨t, e⟩ h => by
    subst e; rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1]; exact h
  rcases Nat.le_total m n with e | e <;> obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le e
  · simpa [get (ext_prefix seed m k) hm] using h'
  · simpa [get (ext_prefix seed n k) h'] using hm.symm

theorem step_get {seed n p} (h1 : (ext seed n).length ≤ p) (h2 : p < (ext seed (n + 1)).length) :
    (ext seed (n + 1))[p]? = (ext seed n)[n + min (n + 1) ((ext seed n).length - n) - 1 - (p - (ext seed n).length)]? := by
  have := len_succ seed n; simp only [ext, step] at *
  rw [List.getElem?_append_right h1, List.getElem?_reverse (by simp; omega), List.getElem?_take_of_lt (by simp; omega),
    List.getElem?_drop]; congr 1; simp; omega

/-- The step whose copy covers `p` (with the length before it), or a proof the string never reaches `p`. -/
def find (seed : List Char) (p n L : Nat) (hL : L = (ext seed n).length) (hp : L ≤ p) :
    PSum {m : Nat × Nat // m.2 = (ext seed m.1).length ∧ m.2 ≤ p ∧ p < (ext seed (m.1 + 1)).length}
      (∀ m, (ext seed m).length ≤ p) :=
  if h : p < L + min (n + 1) (L - n) then .inl ⟨(n, L), hL, hp, by simp only; rw [len_succ, ← hL]; omega⟩
  else if hs : L ≤ n then .inr fun m => Nat.le_trans (stuck (hL ▸ hs) m) (hL ▸ hp)
  else find seed p (n + 1) (L + min (n + 1) (L - n)) (by rw [len_succ, hL]) (by omega)
termination_by p - L

def letter (seed : List Char) (p : Nat) : PSum {c // Letter seed p c} (∀ m, (ext seed m).length ≤ p) :=
  if h : p < seed.length then .inl ⟨seed[p], 0, by simp [ext, h]⟩ else
  match find seed p 0 seed.length rfl (by omega) with
  | .inr h => .inr h
  | .inl ⟨(n, L), hL, h1, h2⟩ =>
    have hL : L = (ext seed n).length := hL; have h1 : L ≤ p := h1; have h2 : p < (ext seed (n + 1)).length := h2
    have : n + min (n + 1) (L - n) - 1 - (p - L) < p := by have := len_succ seed n; omega
    match letter seed (n + min (n + 1) (L - n) - 1 - (p - L)) with
    | .inr h => .inr fun m => absurd (h n) (by have := len_succ seed n; omega)
    | .inl ⟨c, hc⟩ => .inl ⟨c, n + 1, by
        subst hL; rw [step_get h1 h2]
        have hq := List.getElem?_eq_getElem (l := ext seed n) (i := n + min (n + 1) ((ext seed n).length - n) - 1 - (p - (ext seed n).length))
          (by have := len_succ seed n; omega)
        rw [hq, letter_eq hc hq]⟩
termination_by p

/-- The `len` letters from `a`, or a proof the string never reaches them all. -/
def word (seed : List Char) (a : Nat) : (len : Nat) →
    PSum {w : List Char // w.length = len ∧ ∀ i c, w[i]? = some c → Letter seed (a + i) c}
      (∀ m, (ext seed m).length < a + len)
  | 0 => .inl ⟨[], rfl, by simp⟩
  | len + 1 => match letter seed a, word seed (a + 1) len with
    | .inl ⟨c, hc⟩, .inl ⟨w, hl, hw⟩ => .inl ⟨c :: w, by simp [hl], fun i d h => by
        cases i with
        | zero => simp at h; exact h ▸ hc
        | succ i => simpa [Nat.add_assoc, Nat.add_comm 1] using hw i d (by simpa using h)⟩
    | .inr h, _ => .inr fun m => by have := h m; omega
    | _, .inr h => .inr fun m => by have := h m; omega

/-- The password with its proof, or a proof that the string never gets long enough. -/
def solve (seed : List Char) (st len : Nat) : PSum {w // IsPassword seed st len w} (∀ w, ¬ IsPassword seed st len w) :=
  have reach : PSum {n // st - 1 + len ≤ (ext seed n).length} (∀ m, (ext seed m).length < st - 1 + len) :=
    if h0 : st - 1 + len ≤ seed.length then .inl ⟨0, h0⟩ else match find seed (st - 1 + len - 1) 0 seed.length rfl (by omega) with
    | .inl ⟨(n, _), _, _, h⟩ => .inl ⟨n + 1, by simp only at h; omega⟩
    | .inr h => .inr fun m => by have := h m; omega
  match reach, word seed (st - 1) len with
  | .inr h, _ => .inr fun _ ⟨n, hn, _⟩ => absurd hn (by have := h n; omega)
  | _, .inr h => .inr fun _ ⟨n, hn, _⟩ => absurd hn (by have := h n; omega)
  | .inl ⟨n, hn⟩, .inl ⟨w, hl, hw⟩ => .inl ⟨w, n, hn, List.ext_getElem? fun i => by
      by_cases hi : i < len
      · have hq := List.getElem?_eq_getElem (l := ext seed n) (i := st - 1 + i) (by omega)
        have hwi := List.getElem?_eq_getElem (l := w) (i := i) (by omega)
        simp only [List.getElem?_take, hi, ite_true, List.getElem?_drop, hq, hwi, letter_eq (hw i _ hwi) hq]
      · simp [List.getElem?_take, hi]; omega⟩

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
