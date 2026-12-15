import Std.Data.HashMap
open Std

/-! # Day 12: Unfathomable Workshop
Spec: `parse`, `opn` (which cells of a block are empty), `Walk`, `Fewest`, and the type of `solve`. -/

structure Room where
  tmpl : Array (Array Char)
  plan : Array (Array Char)

/-- Each room: its name, then its recursive template, then its mundane plan (two equal halves). -/
def parse (s : String) : HashMap Char Room :=
  HashMap.ofList (((s.splitOn "Room \"").drop 1).map fun b =>
    let ls := (((b.splitOn "\n").drop 1).map (·.trimAscii.toString.toList.toArray)).filter (·.size > 0)
    (b.toList.headD ' ', ⟨(ls.take (ls.length / 2)).toArray, (ls.drop (ls.length / 2)).toArray⟩))

def at' (rows : Array (Array Char)) (r c : Nat) (d : Char) : Char := ((rows[r]?).bind (·[c]?)).getD d

section
variable (rs : HashMap Char Room) (n : Nat)

def tmplAt (X : Char) (i j : Nat) : Char := ((rs[X]?).map fun R => at' R.tmpl i j ' ').getD ' '
def planAt (X : Char) (r c : Nat) : Char := ((rs[X]?).map fun R => at' R.plan r c '#').getD '#'

/-- Is cell `(r, c)` of a level-`k` block of room `X` empty? Level 0 is `X` in mundane mode (`n × n`);
level `k + 1` is `X` in recursive mode: its `n × n` template of letters, each a level-`k` block. -/
def opn : Nat → Char → Nat → Nat → Bool
  | 0, X, r, c => planAt rs X r c == '.'
  | k + 1, X, r, c => opn k (tmplAt rs X (r / n ^ (k + 1)) (c / n ^ (k + 1))) (r % n ^ (k + 1)) (c % n ^ (k + 1))

/-- An empty cell inside the level-`k` block of `X`, which is `n ^ (k + 1)` cells wide. -/
def ok (k : Nat) (X : Char) (v : Nat × Nat) : Bool := v.1 < n ^ (k + 1) && v.2 < n ^ (k + 1) && opn rs n k X v.1 v.2
end

def Adj (a b : Nat × Nat) : Prop :=
  a.1 = b.1 ∧ (a.2 + 1 = b.2 ∨ b.2 + 1 = a.2) ∨ a.2 = b.2 ∧ (a.1 + 1 = b.1 ∨ b.1 + 1 = a.1)

/-- `Walk ok a b m`: `m` steps up, down, left or right from `a` to `b`, all on cells where `ok`. -/
inductive Walk (ok : Nat × Nat → Bool) : Nat × Nat → Nat × Nat → Nat → Prop
  | nil (a) : Walk ok a a 0
  | step {a b c m} : Walk ok a b m → ok b → ok c → Adj b c → Walk ok a c (m + 1)

/-- `m` is the fewest steps from an empty cell in the leftmost column to one in the rightmost. -/
def Fewest (ok : Nat × Nat → Bool) (L m : Nat) : Prop :=
  (∃ s t, s.2 = 0 ∧ t.2 + 1 = L ∧ ok s ∧ ok t ∧ Walk ok s t m) ∧
  ∀ s t m', s.2 = 0 → t.2 + 1 = L → ok s → ok t → Walk ok s t m' → m ≤ m'

theorem Fewest.unique {ok L m m'} (h : Fewest ok L m) (h' : Fewest ok L m') : m = m' := by
  obtain ⟨⟨s, t, h1, h2, h3, h4, h5⟩, h6⟩ := h; obtain ⟨⟨s', t', h1', h2', h3', h4', h5'⟩, h6'⟩ := h'
  exact Nat.le_antisymm (h6 _ _ _ h1' h2' h3' h4' h5') (h6' _ _ _ h1 h2 h3 h4 h5)

/-- The size of the templates, taken from room `T`. -/
def size (rs : HashMap Char Room) : Nat := ((rs['T']?).map (·.tmpl.size)).getD 0

/-! ## Walks and distance labels -/

theorem Walk.trans {ok a b c m m'} (h : Walk ok a b m) : Walk ok b c m' → Walk ok a c (m + m')
  | .nil _ => h
  | .step w hb hc hbc => .step (h.trans w) hb hc hbc

theorem Walk.ok_end {ok a b m} (ha : ok a) : Walk ok a b m → ok b
  | .nil _ => ha
  | .step _ _ hc _ => hc

/-- A distance label that grows by at most one per step (`none` means unreachable). -/
def Lip (ok : Nat × Nat → Bool) (φ : Nat × Nat → Option Nat) : Prop :=
  ∀ u v x, ok u → ok v → Adj u v → φ u = some x → ∃ y, φ v = some y ∧ y ≤ x + 1

theorem Lip.walk {ok φ} (h : Lip ok φ) {a b m} (w : Walk ok a b m) {x} (hx : φ a = some x) :
    ∃ y, φ b = some y ∧ y ≤ x + m := by
  induction w with
  | nil => exact ⟨x, hx, by omega⟩
  | step _ hb hc hbc ih =>
    obtain ⟨y, hy, hle⟩ := ih; obtain ⟨z, hz, hle'⟩ := h _ _ _ hb hc hbc hy; exact ⟨z, hz, by omega⟩

/-- The least of the labels that are present. -/
def ominL (l : List (Option Nat)) : Option Nat := (l.filterMap id).min?

theorem ominL_mem {l : List (Option Nat)} {c} (h : ominL l = some c) : some c ∈ l := by
  simpa using List.min?_mem h

theorem ominL_le {l : List (Option Nat)} {a} (h : some a ∈ l) : ∃ c, ominL l = some c ∧ c ≤ a := by
  cases hm : ominL l with
  | none => simp [ominL] at hm; cases hm _ h
  | some c => exact ⟨c, rfl, (List.min?_eq_some_iff.1 hm).2 a (by simpa)⟩

/-! ## Breadth-first search with a proof -/

def nbrs (u : Nat × Nat) : List (Nat × Nat) :=
  [(u.1 + 1, u.2), (u.1, u.2 + 1)] ++ (if 0 < u.1 then [(u.1 - 1, u.2)] else []) ++
    (if 0 < u.2 then [(u.1, u.2 - 1)] else [])

theorem mem_nbrs {u v : Nat × Nat} : v ∈ nbrs u ↔ Adj u v := by
  obtain ⟨a, b⟩ := u; obtain ⟨c, d⟩ := v; simp only [nbrs, Adj]; grind

def univ (L : Nat) : List (Nat × Nat) := (List.range L).flatMap fun r => (List.range L).map fun c => (r, c)

theorem mem_univ {L v} : v ∈ univ L ↔ v.1 < L ∧ v.2 < L := by
  obtain ⟨a, b⟩ := v; simp [univ]

theorem filter_lt {α} {p q : α → Bool} {l : List α} (h : ∀ x ∈ l, q x → p x)
    {y} (hy : y ∈ l) (hp : p y) (hq : q y = false) : (l.filter q).length < (l.filter p).length := by
  induction l with
  | nil => simp at hy
  | cons a l ih =>
    have := List.countP_mono_left (l := l) (p := q) (q := p) (by grind)
    simp only [List.countP_eq_length_filter] at this; grind

def next (ok : Nat × Nat → Bool) (vis : Nat × Nat → Option Nat) (fr : List (Nat × Nat)) : List (Nat × Nat) :=
  fr.flatMap fun u => (nbrs u).filter fun v => ok u && ok v && (vis v).isNone

theorem mem_next (ok : Nat × Nat → Bool) {vis fr v} : v ∈ next ok vis fr ↔ ∃ u ∈ fr, Adj u v ∧ ok u ∧ ok v ∧ vis v = none := by
  simp [next, mem_nbrs, and_assoc]

/-- Layer by layer: `vis` labels the cells found so far, `fr` those found at distance `k`. -/
def bfs (ok : Nat × Nat → Bool) (L : Nat) (hok : ∀ v, ok v → v.1 < L ∧ v.2 < L) (vis : Nat × Nat → Option Nat)
    (fr : List (Nat × Nat)) (k : Nat) : Nat × Nat → Option Nat :=
  if h : next ok vis fr = [] then vis
  else bfs ok L hok (fun w => if w ∈ next ok vis fr then some (k + 1) else vis w) (next ok vis fr) (k + 1)
termination_by ((univ L).filter fun v => (vis v).isNone).length
decreasing_by
  obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ h
  obtain ⟨u, -, -, -, hv1, hv2⟩ := (mem_next ok).1 hv
  refine filter_lt (fun x _ hx => ?_) (mem_univ.2 (hok v hv1)) (by simp [hv2]) (by simp [hv])
  split at hx <;> simp_all

theorem bfs_spec (ok : Nat × Nat → Bool) (L : Nat) (hok : ∀ v, ok v → v.1 < L ∧ v.2 < L) (seeds : List (Nat × Nat)) :
    ∀ vis fr k, (∀ v x, vis v = some x → x ≤ k ∧ ∃ s ∈ seeds, Walk ok s v x) →
    (∀ v, vis v = some k ↔ v ∈ fr) →
    (∀ u v x, ok u → ok v → Adj u v → vis u = some x → x < k → ∃ y, vis v = some y ∧ y ≤ x + 1) →
    (∀ s ∈ seeds, vis s = some 0) →
    let d := bfs ok L hok vis fr k
    (∀ s ∈ seeds, d s = some 0) ∧ Lip ok d ∧ ∀ v x, d v = some x → ∃ s ∈ seeds, Walk ok s v x := by
  intro vis fr k
  induction vis, fr, k using bfs.induct ok L hok with
  | case1 vis fr k h =>
    intro ha hb hc hd; rw [bfs]; simp only [h, ↓reduceDIte]
    refine ⟨hd, fun u v x hu hv huv hx => ?_, fun v x hx => (ha v x hx).2⟩
    have := (mem_next ok (vis := vis) (fr := fr) (v := v)).2; cases hvv : vis v <;> grind
  | case2 vis fr k h ih =>
    intro ha hb hc hd; rw [bfs]; simp only [h, ↓reduceDIte]
    have mn := fun v => mem_next ok (vis := vis) (fr := fr) (v := v)
    apply ih <;> simp only [dite_eq_ite] <;> try grind
    · intro v x hx; split at hx <;> try grind
      obtain ⟨u, hu, huv, hu1, hv1, -⟩ := (mn v).1 ‹_›
      obtain ⟨-, s, hs, w⟩ := ha u k ((hb u).2 hu)
      exact ⟨by grind, s, hs, by cases hx; exact .step w hu1 hv1 huv⟩
    · intro u v x hu hv huv hx hk; have := (mn v).2; have := ha v; cases hvv : vis v <;> grind

/-! ## Geometry of blocks inside blocks -/

/-- The doorway in the middle of side `q` (north, east, south, west) of an `L × L` block. -/
def port (L q : Nat) : Nat × Nat :=
  match q with | 0 => (0, L / 2) | 1 => (L / 2, L - 1) | 2 => (L - 1, L / 2) | _ => (L / 2, 0)

def onSide (L q : Nat) (a : Nat × Nat) : Prop :=
  match q with | 0 => a.1 = 0 | 1 => a.2 + 1 = L | 2 => a.1 + 1 = L | _ => a.2 = 0

instance (L q a) : Decidable (onSide L q a) := by unfold onSide; split <;> infer_instance

/-- Cell `a` of the sub-block in row `ij.1`, column `ij.2`. -/
def lift (L : Nat) (ij a : Nat × Nat) : Nat × Nat := (ij.1 * L + a.1, ij.2 * L + a.2)

/-- The neighbouring sub-block through side `q`. -/
def nb (n : Nat) (ij : Nat × Nat) : Nat → Option (Nat × Nat)
  | 0 => if 0 < ij.1 then some (ij.1 - 1, ij.2) else none
  | 1 => if ij.2 + 1 < n then some (ij.1, ij.2 + 1) else none
  | 2 => if ij.1 + 1 < n then some (ij.1 + 1, ij.2) else none
  | _ => if 0 < ij.2 then some (ij.1, ij.2 - 1) else none

def opp (q : Nat) : Nat := (q + 2) % 4

theorem dm {L i a : Nat} (ha : a < L) : (i * L + a) / L = i ∧ (i * L + a) % L = a := by
  simp [Nat.add_comm _ a, Nat.add_mul_div_right _ _ (by omega : 0 < L), Nat.div_eq_of_lt ha, Nat.mod_eq_of_lt ha]

theorem blk_eq {L i j a b : Nat} (ha : a < L) (hb : b < L) (h : i * L + a = j * L + b) : i = j ∧ a = b := by
  have h1 := dm (i := i) ha; have h2 := dm (i := j) hb; rw [h] at h1; omega

theorem blk_succ {L i j a b : Nat} (ha : a < L) (hb : b < L) (h : i * L + a + 1 = j * L + b) :
    (i = j ∧ b = a + 1) ∨ (j = i + 1 ∧ a + 1 = L ∧ b = 0) := by
  by_cases h' : a + 1 < L
  · have := blk_eq h' hb (by omega : i * L + (a + 1) = j * L + b); omega
  · have := blk_eq (by omega : 0 < L) hb (by rw [Nat.add_mul]; omega : (i + 1) * L + 0 = j * L + b); omega

theorem odd_pow {n : Nat} (hn : n % 2 = 1) (k : Nat) : n ^ k % 2 = 1 := by rw [Nat.pow_mod, hn, Nat.one_pow]

theorem lt_blk {n k i a : Nat} (hi : i < n) (ha : a < n ^ k) : i * n ^ k + a < n ^ (k + 1) := by
  have := Nat.mul_le_mul_right (n ^ k) hi; rw [Nat.succ_mul] at this; rw [Nat.pow_succ, Nat.mul_comm (n ^ k) n]; omega

theorem decomp {n k : Nat} (hn : n % 2 = 1) {v : Nat × Nat} (h1 : v.1 < n ^ (k + 1)) (h2 : v.2 < n ^ (k + 1)) :
    ∃ i j a b, i < n ∧ j < n ∧ a < n ^ k ∧ b < n ^ k ∧ v = lift (n ^ k) (i, j) (a, b) := by
  have := odd_pow hn k; rw [Nat.pow_succ] at h1 h2
  exact ⟨v.1 / n ^ k, v.2 / n ^ k, v.1 % n ^ k, v.2 % n ^ k, Nat.div_lt_of_lt_mul h1,
    Nat.div_lt_of_lt_mul h2, Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega),
    by obtain ⟨x, y⟩ := v; simp only [lift, Nat.div_add_mod']⟩

theorem cross {L n i j i' j' a b a' b' : Nat} (hi' : i' < n) (hj' : j' < n)
    (ha : a < L) (hb : b < L) (ha' : a' < L) (hb' : b' < L)
    (h : Adj (lift L (i, j) (a, b)) (lift L (i', j') (a', b'))) (hne : (i, j) ≠ (i', j')) :
    ∃ q < 4, nb n (i, j) q = some (i', j') ∧ onSide L q (a, b) ∧ ((a, b) = port L q → (a', b') = port L (opp q)) := by
  simp only [Adj, lift] at h
  rcases h with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
  · have := blk_eq ha ha' h1; have := blk_succ hb hb' h2; exact ⟨1, by simp [nb, onSide, opp, port]; grind⟩
  · have := blk_eq ha ha' h1; have := blk_succ hb' hb h2; exact ⟨3, by simp [nb, onSide, opp, port]; grind⟩
  · have := blk_eq hb hb' h1; have := blk_succ ha ha' h2; exact ⟨2, by simp [nb, onSide, opp, port]; grind⟩
  · have := blk_eq hb hb' h1; have := blk_succ ha' ha h2; exact ⟨0, by simp [nb, onSide, opp, port]; grind⟩

theorem facing {L n : Nat} (hL : 1 ≤ L) {ij ij' : Nat × Nat} {q : Nat} (hq : q < 4) (h : nb n ij q = some ij') :
    Adj (lift L ij' (port L (opp q))) (lift L ij (port L q)) := by
  obtain ⟨i, j⟩ := ij; have := Nat.le_mul_of_pos_left (n := i) L; have := Nat.le_mul_of_pos_left (n := j) L
  match q, hq, h with
  | 0, _, h | 1, _, h | 2, _, h | 3, _, h =>
    simp only [nb] at h; split at h <;> cases h
    all_goals simp [lift, port, opp, Adj, Nat.add_mul, Nat.sub_mul]; grind

theorem nb_lt {n i j q ij'} (hi : i < n) (hj : j < n) (h : nb n (i, j) q = some ij') : ij'.1 < n ∧ ij'.2 < n := by
  unfold nb at h; split at h <;> split at h <;> cases h <;> simp <;> omega

theorem port_lt {L q : Nat} (hL : L % 2 = 1) : (port L q).1 < L ∧ (port L q).2 < L := by
  unfold port; split <;> simp <;> omega

theorem port_big {n k q : Nat} (hn : n % 2 = 1) (hq : q < 4) :
    port (n ^ (k + 1)) q = lift (n ^ k) (port n q) (port (n ^ k) q) := by
  have hL := odd_pow hn k; rw [Nat.pow_succ]; generalize n ^ k = L at *
  obtain ⟨c, rfl⟩ : ∃ c, n = 2 * c + 1 := ⟨n / 2, by omega⟩
  have e : L * (2 * c + 1) = 2 * (c * L) + L := by grind
  have h1 : (2 * c + 1) / 2 = c := by omega
  obtain rfl | rfl | rfl | rfl : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
  all_goals simp [port, lift, e, h1, Nat.mul_assoc]; omega

theorem side_lift {n k q i j a b : Nat} (hn : n % 2 = 1) (hi : i < n) (hj : j < n) (ha : a < n ^ k)
    (hb : b < n ^ k) (hq : q < 4) (h : onSide (n ^ (k + 1)) q (lift (n ^ k) (i, j) (a, b))) :
    onSide n q (i, j) ∧ onSide (n ^ k) q (a, b) := by
  have hL := odd_pow hn k; rw [Nat.pow_succ] at h; generalize n ^ k = L at *
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have e : L * (m + 1) = m * L + (L - 1) + 1 := by rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm]; omega
  match q, hq with
  | 0, _ | 3, _ => simp only [onSide, lift, Nat.add_eq_zero_iff, Nat.mul_eq_zero] at h ⊢; omega
  | 1, _ => simp only [onSide, lift, e] at h ⊢; have := blk_eq hb (by omega : L - 1 < L) (by omega : j * L + b = m * L + (L - 1)); omega
  | 2, _ => simp only [onSide, lift, e] at h ⊢; have := blk_eq ha (by omega : L - 1 < L) (by omega : i * L + a = m * L + (L - 1)); omega

/-! ## Blocks of every level, from single cells up

For the proof, a level-`k` block is `n ^ k` wide: level 0 is a single cell, level `k + 1` an `n × n` grid of
level-`k` blocks: the cells of the plan at level 1, the template's letters above. The spec's level `k` is level
`k + 1` here (`ok_eq`). -/

section
variable (rs : HashMap Char Room) (n : Nat)

def sub : Nat → Char → Nat → Nat → Char | 0 => planAt rs | _ + 1 => tmplAt rs

def opn' : Nat → Char → Nat → Nat → Bool
  | 0, c, _, _ => c == '.'
  | k + 1, X, r, c => opn' k (sub rs k X (r / n ^ k) (c / n ^ k)) (r % n ^ k) (c % n ^ k)

def cell (k : Nat) (X : Char) (v : Nat × Nat) : Bool := v.1 < n ^ k && v.2 < n ^ k && opn' rs n k X v.1 v.2
end

theorem ok_eq {rs n} (k : Nat) : ok rs n k = cell rs n (k + 1) := by
  have : ∀ k X r c, opn rs n k X r c = opn' rs n (k + 1) X r c := by
    intro k; induction k with
    | zero => simp [opn, opn', sub]
    | succ k ih => intro X r c; rw [opn, ih]; rfl
  funext X v; simp [ok, cell, this]

theorem cell_lt {rs n k X v} (h : cell rs n k X v = true) : v.1 < n ^ k ∧ v.2 < n ^ k := by
  simp only [cell, Bool.and_eq_true, decide_eq_true_eq] at h; exact ⟨h.1.1, h.1.2⟩

theorem cell_lift {rs n k X i j} {a : Nat × Nat} (hi : i < n) (hj : j < n) (ha : a.1 < n ^ k) (hb : a.2 < n ^ k) :
    cell rs n (k + 1) X (lift (n ^ k) (i, j) a) = cell rs n k (sub rs k X i j) a := by
  simp only [cell, lift, opn', (dm ha).1, (dm ha).2, (dm hb).1, (dm hb).2, lt_blk hi ha, lt_blk hj hb, ha, hb,
    decide_true, Bool.true_and]

theorem lift_walk {rs n k X i j} (hi : i < n) (hj : j < n) {a b m} (w : Walk (cell rs n k (sub rs k X i j)) a b m) :
    Walk (cell rs n (k + 1) X) (lift (n ^ k) (i, j) a) (lift (n ^ k) (i, j) b) m := by
  have hf : ∀ v, cell rs n k (sub rs k X i j) v → cell rs n (k + 1) X (lift (n ^ k) (i, j) v) := fun v hv => by
    rw [cell_lift hi hj (cell_lt hv).1 (cell_lt hv).2]; exact hv
  induction w with
  | nil => exact .nil _
  | step _ hb hc hbc ih => exact .step ih (hf _ hb) (hf _ hc) (by simp only [Adj, lift] at hbc ⊢; omega)

/-- Where a walk from source `s` may start: its doorway, or (`s = 4`) any open cell on the west side. -/
def Start (ok : Nat × Nat → Bool) (L s : Nat) (a : Nat × Nat) : Prop :=
  if s < 4 then a = port L s else a.2 = 0 ∧ a.1 < L ∧ ok a = true

theorem start_lt {ok L s a} (hL : L % 2 = 1) (h : Start ok L s a) : a.1 < L ∧ a.2 < L := by
  unfold Start at h; split at h
  · subst h; exact port_lt hL
  · omega

/-- Does sub-block `ij` hold (part of) source `s`? -/
def src (n s : Nat) (ij : Nat × Nat) : Prop := if s < 4 then ij = port n s else ij.2 = 0

instance (n s ij) : Decidable (src n s ij) := by unfold src; split <;> infer_instance

theorem start_lift {rs n k X s i j} {a : Nat × Nat} (hn : n % 2 = 1) (hi : i < n) (hj : j < n) (ha : a.1 < n ^ k)
    (hb : a.2 < n ^ k) : Start (cell rs n (k + 1) X) (n ^ (k + 1)) s (lift (n ^ k) (i, j) a) ↔
      src n s (i, j) ∧ Start (cell rs n k (sub rs k X i j)) (n ^ k) s a := by
  have hL := odd_pow hn k; unfold Start src; split
  · have p1 := port_lt (L := n ^ k) (q := s) hL; have p2 := port_lt (L := n) (q := s) hn
    rw [port_big hn ‹_›]; obtain ⟨x, y⟩ := a; simp only [lift, Prod.mk.injEq]
    constructor
    · intro ⟨h1, h2⟩; have := blk_eq ha p1.1 h1; have := blk_eq hb p1.2 h2; simp_all
    · grind
  · rw [cell_lift hi hj ha hb]; simp only [lift, lt_blk hi ha, true_and, Nat.add_eq_zero_iff, Nat.mul_eq_zero]; grind

/-! ## Distances by levels

For each room `X`, level `k` and source `s` (a doorway `0..3`, or `4`: the whole west side), `psi` labels
the cells of the level-`k` block of `X` with their distance from the source inside the block. A cell of
sub-block `ij` is reached from the source inside `ij`, or through a doorway `q` of `ij`, entered from the
neighbouring sub-block at distance `b ij q`. Only the doorway tables `B` and `M` are computed; checks then
make it exact everywhere (`Good`). -/

structure Lvl where
  B : HashMap (Char × Nat) (Array (Option Nat)) := {}
  M : HashMap (Char × Nat × Nat) Nat := {}
deriving Inhabited

/-- From source `s`, distance to entering sub-block `ij` through its doorway `q`. -/
def Lvl.b (l : Lvl) (n : Nat) (X : Char) (s : Nat) (ij : Nat × Nat) (q : Nat) : Option Nat :=
  ((l.B[(X, s)]?).bind fun a => a[(ij.1 * n + ij.2) * 4 + q]?).join

/-- From source `s`, distance to doorway `q` of the level-`k` block of `X` (a single cell at level 0). -/
def Mt (ls : Nat → Lvl) : Nat → Char → Nat → Nat → Option Nat
  | 0, c, _, _ => if c == '.' then some 0 else none
  | k + 1, X, s, q => (ls (k + 1)).M[(X, s, q)]?

/-- The best way to a cell of a sub-block: from the source in it (`f s`), or through doorway `q`
(reached at `b q`), then `f q` more. -/
def comb (s : Nat) (p : Prop) [Decidable p] (b f : Nat → Option Nat) : Option Nat :=
  ominL ((if p then f s else none) :: (List.range 4).map fun q => (b q).bind fun x => (f q).map (x + ·))

theorem comb_some {s p} [Decidable p] {b f y} (h : comb s p b f = some y) :
    (p ∧ f s = some y) ∨ ∃ q < 4, ∃ x z, b q = some x ∧ f q = some z ∧ y = x + z := by
  have := ominL_mem h; simp [Option.bind_eq_some_iff] at this; grind

theorem comb_le {s p} [Decidable p] {b f y z} (h : (p ∧ f s = some y) ∨ ∃ q < 4, ∃ x w, b q = some x ∧ f q = some w ∧ y = x + w)
    (hz : y ≤ z) : ∃ c, comb s p b f = some c ∧ c ≤ z := by
  refine (ominL_le (a := y) ?_).imp fun c h => ⟨h.1, by omega⟩
  simp [Option.bind_eq_some_iff]; grind

theorem comb_congr {s p} [Decidable p] {b f g} (hs : s < 5) (h : ∀ t < 5, f t = g t) : comb s p b f = comb s p b g := by
  simp only [comb, h s hs]; congr 2; exact List.map_congr_left fun q hq => by rw [h q (by simp at hq; omega)]

def psi (rs : HashMap Char Room) (n : Nat) (ls : Nat → Lvl) : Nat → Char → Nat → Nat × Nat → Option Nat
  | 0, X, _, _ => if X == '.' then some 0 else none
  | k + 1, X, s, v => comb s (src n s (v.1 / n ^ k, v.2 / n ^ k)) ((ls (k + 1)).b n X s (v.1 / n ^ k, v.2 / n ^ k)) fun t =>
      psi rs n ls k (sub rs k X (v.1 / n ^ k) (v.2 / n ^ k)) t (v.1 % n ^ k, v.2 % n ^ k)

/-- `ψ` is the exact distance from source `s` within a block of width `L`, `none` on doorless
sides, and `M` gives its values at the four doorways. -/
structure Good (ok : Nat × Nat → Bool) (L s : Nat) (ψ : Nat × Nat → Option Nat) (M : Nat → Option Nat) : Prop where
  lip : Lip ok ψ
  real : ∀ v d, v.1 < L → v.2 < L → ψ v = some d → ∃ a, Start ok L s a ∧ Walk ok a v d
  src0 : ∀ a, Start ok L s a → ok a → ψ a = some 0
  dead : ∀ e q, q < 4 → e.1 < L → e.2 < L → onSide L q e → e ≠ port L q → ¬(s = 4 ∧ q = 3) → ψ e = none
  mat : ∀ q < 4, ψ (port L q) = M q

theorem good0 {rs n ls X s} : Good (cell rs n 0 X) (n ^ 0) s (psi rs n ls 0 X s) (Mt ls 0 X s) := by
  have h : ∀ v, cell rs n 0 X v → v = (0, 0) := fun v h => by obtain ⟨x, y⟩ := v; simp [cell] at h; simp; omega
  have hS : ∀ v : Nat × Nat, v.1 < n ^ 0 → v.2 < n ^ 0 → X = '.' → Start (cell rs n 0 X) (n ^ 0) s v := fun ⟨x, y⟩ h1 h2 hX => by
    simp at h1 h2; subst h1 h2; unfold Start; split <;> simp [port, cell, opn', hX] <;> split <;> rfl
  refine ⟨fun u v _ hu hv huv _ => ?_, fun v d h1 h2 hv => ?_, fun a _ hok => ?_, fun e q _ h1 h2 _ hp _ => ?_, fun _ _ => rfl⟩
  · rw [h u hu, h v hv] at huv; simp [Adj] at huv
  · simp [psi] at hv; obtain ⟨hX, rfl⟩ := hv; exact ⟨v, hS v h1 h2 hX, .nil _⟩
  · simp [cell, opn'] at hok; simp [psi, hok.2]
  · obtain ⟨x, y⟩ := e; simp at h1 h2; subst h1 h2; refine absurd ?_ hp; unfold port; split <;> simp

/-- Decide a conjunction of bounded quantifiers piece by piece. -/
macro "dec" : tactic => `(tactic| ((repeat' (first | refine @instDecidableAnd _ _ ?_ ?_ | refine @Nat.decidableBallLT _ _ fun _ _ => ?_)); all_goals infer_instance))

/-- Is doorway `q` of sub-block `ij` open? -/
def door (rs : HashMap Char Room) (n k : Nat) (X : Char) (ij : Nat × Nat) (q : Nat) : Bool :=
  cell rs n k (sub rs k X ij.1 ij.2) (port (n ^ k) q)

/-- The label at doorway `q` of sub-block `ij`, from the entry labels `b` and the doorway labels `m` below. -/
def val (rs : HashMap Char Room) (n k : Nat) (X : Char) (s : Nat) (b : Nat × Nat → Nat → Option Nat)
    (m : Char → Nat → Nat → Option Nat) (ij : Nat × Nat) (q : Nat) : Option Nat :=
  comb s (src n s ij) (b ij) fun t => m (sub rs k X ij.1 ij.2) t q

/-- The entry labels are consistent: no step through a doorway beats one; each is one more than the label
on the other side; doorless sides get no label, and `M` is read off at the doorways. -/
def StepOK (rs : HashMap Char Room) (n k : Nat) (ls : Nat → Lvl) (X : Char) (s : Nat) : Prop :=
  let b := (ls (k + 1)).b n X s; let v := val rs n k X s b (Mt ls k)
  (∀ i < n, ∀ j < n, ∀ q < 4, ∀ x ∈ v (i, j) q, ∀ ij ∈ nb n (i, j) q, door rs n k X (i, j) q →
    door rs n k X ij (opp q) → ∃ y ∈ b ij (opp q), y ≤ x + 1) ∧
  (∀ i < n, ∀ j < n, ∀ q < 4, ∀ d ∈ b (i, j) q, ∃ ij ∈ nb n (i, j) q, door rs n k X (i, j) q ∧
    door rs n k X ij (opp q) ∧ 0 < d ∧ v ij (opp q) = some (d - 1)) ∧
  (∀ i < n, ∀ j < n, ∀ q < 4, onSide n q (i, j) → (i, j) ≠ port n q → ¬(s = 4 ∧ q = 3) → v (i, j) q = none) ∧
  ∀ q < 4, Mt ls (k + 1) X s q = v (port n q) q

instance (rs n k ls X s) : Decidable (StepOK rs n k ls X s) := by unfold StepOK; dec

theorem psi_lift {rs n ls k X s} {a : Nat × Nat} {i j} (ha : a.1 < n ^ k) (hb : a.2 < n ^ k) :
    psi rs n ls (k + 1) X s (lift (n ^ k) (i, j) a) =
      comb s (src n s (i, j)) ((ls (k + 1)).b n X s (i, j)) fun t => psi rs n ls k (sub rs k X i j) t a := by
  simp only [psi, lift, (dm ha).1, (dm ha).2, (dm hb).1, (dm hb).2]

section StepProof
variable {rs : HashMap Char Room} {n : Nat} {ls : Nat → Lvl} {k : Nat} {X : Char} {s : Nat}
  (hn : n % 2 = 1) (hs5 : s < 5)
  (IH : ∀ i < n, ∀ j < n, ∀ t < 5, Good (cell rs n k (sub rs k X i j)) (n ^ k) t
    (psi rs n ls k (sub rs k X i j) t) (Mt ls k (sub rs k X i j) t))
  (hc : StepOK rs n k ls X s)
include hn hs5 IH hc

omit hc in
theorem psi_port {i j q} (hi : i < n) (hj : j < n) (hq : q < 4) :
    psi rs n ls (k + 1) X s (lift (n ^ k) (i, j) (port (n ^ k) q)) = val rs n k X s ((ls (k + 1)).b n X s) (Mt ls k) (i, j) q := by
  have := port_lt (L := n ^ k) (q := q) (odd_pow hn k)
  rw [psi_lift this.1 this.2]; exact comb_congr hs5 fun t ht => (IH i hi j hj t ht).mat q hq

theorem st_real : ∀ v d, v.1 < n ^ (k + 1) → v.2 < n ^ (k + 1) → psi rs n ls (k + 1) X s v = some d →
    ∃ a, Start (cell rs n (k + 1) X) (n ^ (k + 1)) s a ∧ Walk (cell rs n (k + 1) X) a v d := by
  have pl := fun q => port_lt (L := n ^ k) (q := q) (odd_pow hn k)
  intro v d; induction d using Nat.strongRecOn generalizing v with | ind d ihd => ?_
  intro h1 h2 h
  obtain ⟨i, j, a, b, hi, hj, ha, hb, rfl⟩ := decomp hn h1 h2
  rw [psi_lift ha hb] at h
  rcases comb_some h with ⟨hp, hψ⟩ | ⟨q, hq, x, z, hx, hz, rfl⟩
  · obtain ⟨a', ha', w⟩ := (IH i hi j hj s hs5).real _ d ha hb hψ
    exact ⟨_, (start_lift hn hi hj (start_lt (odd_pow hn k) ha').1 (start_lt (odd_pow hn k) ha').2).2 ⟨hp, ha'⟩, lift_walk hi hj w⟩
  · obtain ⟨ij, hnb, hd1, hd2, hx0, hv⟩ := hc.2.1 i hi j hj q hq x hx
    obtain ⟨hi', hj'⟩ := nb_lt hi hj hnb
    have hq' : opp q < 4 := by unfold opp; omega
    obtain ⟨a0, hs0, w1⟩ := ihd (x - 1) (by omega) _ (lt_blk hi' (pl _).1) (lt_blk hj' (pl _).2)
      ((psi_port hn hs5 IH hi' hj' hq').trans hv)
    obtain ⟨a'', hst, w2⟩ := (IH i hi j hj q (by omega)).real _ z ha hb hz
    simp only [Start, hq, ↓reduceIte] at hst; subst hst
    rw [door, ← cell_lift hi hj (pl q).1 (pl q).2] at hd1; rw [door, ← cell_lift hi' hj' (pl _).1 (pl _).2] at hd2
    exact ⟨a0, hs0, Nat.sub_add_cancel hx0 ▸ (Walk.step w1 hd2 hd1 (facing (by have := odd_pow hn k; omega) hq hnb)).trans
      (lift_walk hi hj w2)⟩

omit hc in
theorem st_src0 : ∀ a, Start (cell rs n (k + 1) X) (n ^ (k + 1)) s a → cell rs n (k + 1) X a →
    psi rs n ls (k + 1) X s a = some 0 := by
  intro a hst hok
  obtain ⟨i, j, a1, b1, hi, hj, ha, hb, rfl⟩ := decomp hn (cell_lt hok).1 (cell_lt hok).2
  obtain ⟨hp, hst⟩ := (start_lift hn hi hj ha hb).1 hst
  rw [cell_lift hi hj ha hb] at hok; rw [psi_lift ha hb]
  obtain ⟨c, h, hc⟩ := comb_le (f := fun t => psi rs n ls k (sub rs k X i j) t (a1, b1))
    (.inl ⟨hp, (IH i hi j hj s hs5).src0 _ hst hok⟩) (Nat.le_refl 0); rw [h, Nat.le_zero.1 hc]

omit hn hc in
/-- A cell on side `q` of a sub-block, other than its doorway, gets no label (unless it starts a walk). -/
theorem st_off {i j a b q} (hi : i < n) (hj : j < n) (ha : a < n ^ k) (hb : b < n ^ k) (hq : q < 4)
    (hs : onSide (n ^ k) q (a, b)) (hp : (a, b) ≠ port (n ^ k) q) (h4 : ¬(s = 4 ∧ j = 0 ∧ q = 3)) :
    psi rs n ls (k + 1) X s (lift (n ^ k) (i, j) (a, b)) = none := by
  rw [psi_lift ha hb]; refine Option.eq_none_iff_forall_ne_some.2 fun c h => ?_
  rcases comb_some h with ⟨hp', hψ⟩ | ⟨q', hq', z, w, -, hw, -⟩
  · rw [(IH i hi j hj s hs5).dead (a, b) q hq ha hb hs hp (fun ⟨h, h'⟩ => h4 ⟨h, by simpa [src, h] using hp', h'⟩)] at hψ
    cases hψ
  · rw [(IH i hi j hj q' (by omega)).dead (a, b) q hq ha hb hs hp (by omega)] at hw; cases hw

theorem st_lip : Lip (cell rs n (k + 1) X) (psi rs n ls (k + 1) X s) := by
  intro u v x hu hv huv hx
  obtain ⟨i, j, a, b, hi, hj, ha, hb, rfl⟩ := decomp hn (cell_lt hu).1 (cell_lt hu).2
  obtain ⟨i', j', a', b', hi', hj', ha', hb', rfl⟩ := decomp hn (cell_lt hv).1 (cell_lt hv).2
  rw [cell_lift hi hj ha hb] at hu; rw [cell_lift hi' hj' ha' hb'] at hv; rw [psi_lift ha' hb']
  by_cases same : (i, j) = (i', j')
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same; rw [psi_lift ha hb] at hx
    have hab : Adj (a, b) (a', b') := by simp only [Adj, lift] at huv ⊢; omega
    rcases comb_some hx with ⟨hp, hψ⟩ | ⟨q, hq, z, w, hz, hw, rfl⟩
    · obtain ⟨y, hy, hle⟩ := (IH i hi j hj s hs5).lip _ _ _ hu hv hab hψ
      exact comb_le (.inl ⟨hp, hy⟩) (by omega)
    · obtain ⟨y, hy, hle⟩ := (IH i hi j hj q (by omega)).lip _ _ _ hu hv hab hw
      exact comb_le (.inr ⟨q, hq, z, y, hz, hy, rfl⟩) (by omega)
  obtain ⟨q, hq, hnb, hside, hpp⟩ := cross hi' hj' ha hb ha' hb' huv same
  -- the step leaves sub-block (i, j) through its doorway q
  have hp : (a, b) = port (n ^ k) q := by
    refine Classical.byContradiction fun hp => ?_
    rw [st_off hs5 IH hi hj ha hb hq hside hp ?_] at hx; · cases hx
    rintro ⟨-, rfl, rfl⟩; simp [nb] at hnb
  have hq2 : opp q < 4 := by unfold opp; omega
  rw [hp, psi_port hn hs5 IH hi hj hq] at hx; rw [hp] at hu; rw [hpp hp] at hv ⊢
  obtain ⟨y, hy, hle⟩ := hc.1 i hi j hj q hq x hx _ hnb hu hv
  exact comb_le (.inr ⟨opp q, hq2, y, 0, hy, (IH i' hi' j' hj' _ (by omega)).src0 _ (by simp [Start, hq2]) hv, rfl⟩)
    (by omega)

theorem st_dead : ∀ e q, q < 4 → e.1 < n ^ (k + 1) → e.2 < n ^ (k + 1) → onSide (n ^ (k + 1)) q e →
    e ≠ port (n ^ (k + 1)) q → ¬(s = 4 ∧ q = 3) → psi rs n ls (k + 1) X s e = none := by
  intro e q hq h1 h2 hside hp hs
  obtain ⟨i, j, a, b, hi, hj, ha, hb, rfl⟩ := decomp hn h1 h2
  obtain ⟨hs1, hs2⟩ := side_lift hn hi hj ha hb hq hside
  by_cases hport : (a, b) = port (n ^ k) q
  · rw [hport, psi_port hn hs5 IH hi hj hq]
    exact hc.2.2.1 i hi j hj q hq hs1 (fun h => hp (by rw [hport, port_big hn hq, ← h])) hs
  · exact st_off hs5 IH hi hj ha hb hq hs2 hport fun ⟨h4, _, h3⟩ => hs ⟨h4, h3⟩

theorem step_good : Good (cell rs n (k + 1) X) (n ^ (k + 1)) s (psi rs n ls (k + 1) X s) (Mt ls (k + 1) X s) :=
  ⟨st_lip hn hs5 IH hc, st_real hn hs5 IH hc, st_src0 hn hs5 IH, st_dead hn hs5 IH hc, fun q hq => by
    have hpn := port_lt (L := n) (q := q) hn
    rw [port_big hn hq, psi_port hn hs5 IH hpn.1 hpn.2 hq, hc.2.2.2 q hq]⟩
end StepProof

/-! ## Computing the doorway tables -/

def names (rs : HashMap Char Room) : List Char := 'T' :: rs.keys

/-- Shortest distances on a small weighted graph (only ever checked, never trusted). -/
def spfa (V : Nat) (adj : Array (List (Nat × Nat))) (init : List (Nat × Nat)) : Array (Option Nat) := Id.run do
  let mut d : Array (Option Nat) := Array.replicate V none
  let mut q := init.toArray
  let mut i := 0
  for _ in [0:V * V] do
    if h : i < q.size then
      let (u, x) := q[i]; i := i + 1
      if (d[u]?.join).all (x < ·) then
        d := d.set! u (some x); q := (adj[u]?.getD []).foldl (fun q (v, w) => q.push (v, x + w)) q
    else break
  return d

def up (rs : HashMap Char Room) (n k : Nat) (m : Char → Nat → Nat → Option Nat) : Lvl :=
  (names rs).foldl (fun l X =>
    -- from sub-block `(i, j)` with distances `f r` to its doorways, step into the neighbours
    let outs := fun i j (f : Nat → Option Nat) => (List.range 4).filterMap fun r => (f r).bind fun w =>
      (nb n (i, j) r).bind fun ij => if door rs n k X (i, j) r && door rs n k X ij (opp r)
        then some ((ij.1 * n + ij.2) * 4 + opp r, w + 1) else none
    let adj := (Array.range (n * n * 4)).map fun u => outs (u / 4 / n) (u / 4 % n) (m (sub rs k X (u / 4 / n) (u / 4 % n)) (u % 4))
    (List.range 5).foldl (fun l s =>
      let init := (List.range (n * n)).flatMap fun c =>
        if src n s (c / n, c % n) then outs (c / n) (c % n) (m (sub rs k X (c / n) (c % n)) s) else []
      let l := { l with B := l.B.insert (X, s) (spfa (n * n * 4) adj init) }
      (List.range 4).foldl (fun l q =>
        (val rs n k X s (l.b n X s) m (port n q) q).elim l fun x => { l with M := l.M.insert (X, s, q) x }) l) l) {}

def levels (rs : HashMap Char Room) (n K : Nat) : Array Lvl :=
  (List.range K).foldl (fun acc k => acc.push (up rs n k (Mt (fun j => acc[j]!) k))) #[{}]

/-- Everything the fast path needs, all checked at run time. -/
def Fast (rs : HashMap Char Room) (n : Nat) (ls : Nat → Lvl) (K : Nat) : Prop :=
  n % 2 = 1 ∧ (∀ X ∈ names rs, ∀ i < n, ∀ j < n, tmplAt rs X i j ∈ names rs) ∧
  ∀ k < K, ∀ X ∈ names rs, ∀ s < 5, StepOK rs n k ls X s

instance (rs n ls K) : Decidable (Fast rs n ls K) := by unfold Fast; dec

theorem good_all {rs n ls K} (h : Fast rs n ls K) : ∀ k ≤ K, ∀ X, (k = 0 ∨ X ∈ names rs) → ∀ s < 5,
    Good (cell rs n k X) (n ^ k) s (psi rs n ls k X s) (Mt ls k X s) := by
  obtain ⟨hn, hT, hK⟩ := h
  intro k; induction k with
  | zero => intro _ X _ s _; exact good0
  | succ k ih =>
    intro hk X hX s hs; simp only [Nat.add_one_ne_zero, false_or] at hX
    refine step_good hn hs (fun i hi j hj => ih (by omega) _ ?_) (hK k (by omega) X hX s hs)
    cases k; exact .inl rfl; exact .inr (hT X hX i hi j hj)

/-! ## The answer -/

/-- From an exact distance label from the west side, and the least label on the east side. -/
def answerOf {ok : Nat × Nat → Bool} {L : Nat} (hb : ∀ v, ok v → v.1 < L ∧ v.2 < L) (ψ : Nat × Nat → Option Nat)
    (hlip : Lip ok ψ) (h0 : ∀ a, Start ok L 4 a → ok a → ψ a = some 0)
    (hreal : ∀ v d, v.1 < L → v.2 < L → ψ v = some d → ∃ a, Start ok L 4 a ∧ Walk ok a v d)
    (ans : Option Nat) (h1 : ∀ m, ans = some m → ∃ t, t.2 + 1 = L ∧ t.1 < L ∧ ψ t = some m)
    (h2 : ∀ t y, t.2 + 1 = L → ok t → ψ t = some y → ∃ m, ans = some m ∧ m ≤ y) :
    PSum {m // Fewest ok L m} (∀ m, ¬ Fewest ok L m) :=
  match ans with
  | some m => .inl ⟨m, by
      obtain ⟨t, ht, ht1, hψ⟩ := h1 m rfl; obtain ⟨a, ⟨ha, -, hoka⟩, w⟩ := hreal t m ht1 (by omega) hψ
      refine ⟨⟨a, t, ha, ht, hoka, w.ok_end hoka, w⟩, fun s t m' hs ht hoks hokt w => ?_⟩
      obtain ⟨y, hy, hle⟩ := hlip.walk w (h0 s ⟨hs, (hb s hoks).1, hoks⟩ hoks)
      obtain ⟨m'', hm, hle'⟩ := h2 t y ht hokt hy; cases hm; omega⟩
  | none => .inr fun _ ⟨⟨a, t, ha, ht, hoka, hokt, w⟩, _⟩ => by
      obtain ⟨y, hy, -⟩ := hlip.walk w (h0 a ⟨ha, (hb a hoka).1, hoka⟩ hoka); obtain ⟨m, hm, -⟩ := h2 t y ht hokt hy
      cases hm

/-- The fallback: one breadth-first search over the whole map. -/
def slow (rs : HashMap Char Room) (n K : Nat) :
    PSum {m // Fewest (cell rs n K 'T') (n ^ K) m} (∀ m, ¬ Fewest (cell rs n K 'T') (n ^ K) m) :=
  let ok' := cell rs n K 'T'
  let L := n ^ K
  let seeds := ((List.range L).map (·, 0)).filter ok'
  have hs : ∀ a, a ∈ seeds ↔ Start ok' L 4 a := fun ⟨x, y⟩ => by simp [seeds, Start]; grind
  let d := bfs ok' L (fun _ h => cell_lt h) (fun w => if w ∈ seeds then some 0 else none) seeds 0
  have spec := bfs_spec ok' L (fun _ h => cell_lt h) seeds _ _ _ (fun v x h => by split at h <;> cases h; exact ⟨Nat.le_refl _,
    v, by assumption, .nil _⟩) (by simp) (fun _ _ _ _ _ _ _ _ => by omega) (by simp)
  answerOf (fun _ h => cell_lt h) d spec.2.1 (fun a ha _ => spec.1 a ((hs a).2 ha))
    (fun t y _ _ h => by obtain ⟨a, ha, w⟩ := spec.2.2 t y h; exact ⟨a, (hs a).1 ha, w⟩)
    (ominL ((List.range L).map fun r => d (r, L - 1)))
    (fun m h => by obtain ⟨r, hr, h⟩ := List.mem_map.1 (ominL_mem h); simp at hr; exact ⟨(r, L - 1), by simp; omega, hr, h⟩)
    (fun t y ht hok h => ominL_le (List.mem_map.2 ⟨t.1, List.mem_range.2 (cell_lt hok).1,
      by rw [show (t.1, L - 1) = t from Prod.ext rfl (by omega)]; exact h⟩))

def solveN (rs : HashMap Char Room) (n K : Nat) :
    PSum {m // Fewest (cell rs n K 'T') (n ^ K) m} (∀ m, ¬ Fewest (cell rs n K 'T') (n ^ K) m) :=
  let lv := levels rs n K
  let ls := fun j => lv[j]!
  if h : Fast rs n ls K then
    have hg := good_all h K (Nat.le_refl _) 'T' (.inr (List.mem_cons_self ..)) 4 (by omega)
    have hL := odd_pow h.1 K
    answerOf (fun _ h => cell_lt h) (psi rs n ls K 'T' 4) hg.lip hg.src0 hg.real ((Mt ls K 'T' 4 1))
      (fun _ h => ⟨port (n ^ K) 1, by simp [port]; omega, by simp [port]; omega, by rw [hg.mat 1 (by omega), h]⟩)
      (fun t y ht hok h => by
        by_cases hp : t = port (n ^ K) 1
        · subst hp; exact ⟨y, (hg.mat 1 (by omega)).symm.trans h, Nat.le_refl _⟩
        · rw [hg.dead t 1 (by omega) (cell_lt hok).1 (cell_lt hok).2 ht hp (by omega)] at h
          cases h)
  else slow rs n K

/-- Fewest steps across the workshop after `k - 1` recursive expansions (the puzzle has `k = 9`). -/
def solve (rs : HashMap Char Room) (k : Nat) :
    PSum {m // Fewest (ok rs (size rs) k 'T') (size rs ^ (k + 1)) m}
      (∀ m, ¬ Fewest (ok rs (size rs) k 'T') (size rs ^ (k + 1)) m) := by
  rw [ok_eq]; exact solveN rs (size rs) (k + 1)

def show' {P : Nat → Prop} {β} : PSum {m // P m} β → String
  | .inl ⟨m, _⟩ => toString m
  | .inr _ => "none"

def ex := "Room \"T\":\n\n92tt9\n2929t\nTTt2T\nttt29\n99t9t\n\n##.##\n##..#\n..#..\n#...#\n##.##\n\n\nRoom \"t\":\n\nt9tt9\n9t2tt\nt9t9t\ntt22t\n9tt29\n\n##.##\n##..#\n..#..\n#..##\n##.##\n\n\nRoom \"9\":\n\n92229\nttt9t\nt2ttt\nt9t29\n9tt9t\n\n##.##\n###.#\n..#..\n#.###\n##.##\n\n\nRoom \"2\":\n\n92299\n222t2\n222t2\n9t222\n29229\n\n##.##\n#..##\n..#..\n##..#\n##.##"
#guard show' (solve (parse ex) 1) == "40"
#guard show' (solve (parse ex) 2) == "222"

def main : IO Unit := do
  let rs := parse (← IO.FS.readFile "day12/12.txt")
  IO.println s!"{show' (solve rs 9)} -"
