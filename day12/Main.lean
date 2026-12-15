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

def oadd (a b : Option Nat) : Option Nat := a.bind fun x => b.map (x + ·)

theorem oadd_eq {a b c} : oadd a b = some c ↔ ∃ x y, a = some x ∧ b = some y ∧ c = x + y := by
  cases a <;> cases b <;> simp [oadd] <;> omega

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

theorem fold_get {x : Nat} (l : List (Nat × Nat)) : ∀ (m : HashMap (Nat × Nat) Nat) w,
    (l.foldl (fun m v => m.insert v x) m)[w]? = if w ∈ l then some x else m[w]? := by
  induction l <;> intro m w <;> simp [*, HashMap.getElem?_insert] <;> grind

def next (ok : Nat × Nat → Bool) (vis : HashMap (Nat × Nat) Nat) (fr : List (Nat × Nat)) : List (Nat × Nat) :=
  fr.flatMap fun u => (nbrs u).filter fun v => ok u && ok v && vis[v]?.isNone

theorem mem_next (ok : Nat × Nat → Bool) {vis fr v} : v ∈ next ok vis fr ↔ ∃ u ∈ fr, Adj u v ∧ ok u ∧ ok v ∧ vis[v]? = none := by
  simp [next, mem_nbrs, and_assoc]

/-- Layer by layer: `vis` holds the cells found so far, `fr` those found at distance `k`. -/
def bfsGo (ok : Nat × Nat → Bool) (L : Nat) (hok : ∀ v, ok v → v.1 < L ∧ v.2 < L) (vis : HashMap (Nat × Nat) Nat) (fr : List (Nat × Nat)) (k : Nat) : HashMap (Nat × Nat) Nat :=
  if h : next ok vis fr = [] then vis
  else bfsGo ok L hok ((next ok vis fr).foldl (fun m v => m.insert v (k + 1)) vis) (next ok vis fr) (k + 1)
termination_by ((univ L).filter fun v => vis[v]?.isNone).length
decreasing_by
  obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ h
  obtain ⟨u, -, -, -, hv1, hv2⟩ := (mem_next ok).1 hv
  refine filter_lt (fun x _ hx => ?_) (mem_univ.2 (hok v hv1)) (by simp [hv2]) (by simp [fold_get, hv])
  simp only [fold_get] at hx; split at hx <;> simp_all

def bfs (ok : Nat × Nat → Bool) (L : Nat) (hok : ∀ v, ok v → v.1 < L ∧ v.2 < L) (seeds : List (Nat × Nat)) : HashMap (Nat × Nat) Nat :=
  bfsGo ok L hok (seeds.foldl (fun m v => m.insert v 0) ∅) seeds 0

theorem bfsGo_spec (ok : Nat × Nat → Bool) (L : Nat) (hok : ∀ v, ok v → v.1 < L ∧ v.2 < L) (seeds : List (Nat × Nat)) :
    ∀ vis fr k, (∀ v x, vis[v]? = some x → x ≤ k ∧ ∃ s ∈ seeds, Walk ok s v x) →
    (∀ v, vis[v]? = some k ↔ v ∈ fr) →
    (∀ u v x, ok u → ok v → Adj u v → vis[u]? = some x → x < k → ∃ y, vis[v]? = some y ∧ y ≤ x + 1) →
    (∀ s ∈ seeds, vis[s]? = some 0) →
    let d := bfsGo ok L hok vis fr k
    (∀ s ∈ seeds, d[s]? = some 0) ∧ Lip ok (d[·]?) ∧ ∀ v x, d[v]? = some x → ∃ s ∈ seeds, Walk ok s v x := by
  intro vis fr k
  induction vis, fr, k using bfsGo.induct ok L hok with
  | case1 vis fr k h =>
    intro ha hb hc hd; rw [bfsGo]; simp only [h, ↓reduceDIte]
    refine ⟨hd, fun u v x hu hv huv hx => ?_, fun v x hx => (ha v x hx).2⟩
    have := (mem_next ok (vis := vis) (fr := fr) (v := v)).2; cases hvv : vis[v]? <;> grind
  | case2 vis fr k h ih =>
    intro ha hb hc hd; rw [bfsGo]; simp only [h, ↓reduceDIte]
    have mn := fun v => mem_next ok (vis := vis) (fr := fr) (v := v)
    apply ih <;> simp only [fold_get] <;> try grind
    · intro v x hx; split at hx <;> try grind
      obtain ⟨u, hu, huv, hu1, hv1, -⟩ := (mn v).1 ‹_›
      obtain ⟨-, s, hs, w⟩ := ha u k ((hb u).2 hu)
      exact ⟨by grind, s, hs, by cases hx; exact .step w hu1 hv1 huv⟩

theorem bfs_spec (ok : Nat × Nat → Bool) (L : Nat) (hok : ∀ v, ok v → v.1 < L ∧ v.2 < L) (seeds : List (Nat × Nat)) :
    let d := bfs ok L hok seeds
    (∀ s ∈ seeds, d[s]? = some 0) ∧ Lip ok (d[·]?) ∧ ∀ v x, d[v]? = some x → ∃ s ∈ seeds, Walk ok s v x := by
  apply bfsGo_spec ok L hok <;> simp only [fold_get, HashMap.getElem?_empty] <;> try grind
  intro v x h; split at h <;> cases h; exact ⟨Nat.le_refl _, v, by assumption, .nil _⟩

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

theorem big_pow {n : Nat} (h3 : 3 ≤ n) (k : Nat) : 3 ≤ n ^ (k + 1) := Nat.le_trans h3 (Nat.le_self_pow (by omega) n)

theorem lt_blk {n k i a : Nat} (hi : i < n) (ha : a < n ^ (k + 1)) : i * n ^ (k + 1) + a < n ^ (k + 1 + 1) := by
  have := Nat.mul_le_mul_right (n ^ (k + 1)) hi; rw [Nat.succ_mul] at this
  rw [Nat.pow_succ n (k + 1), Nat.mul_comm (n ^ (k + 1)) n]; omega

theorem decomp {n k : Nat} (h3 : 3 ≤ n) {v : Nat × Nat} (h1 : v.1 < n ^ (k + 1 + 1)) (h2 : v.2 < n ^ (k + 1 + 1)) :
    ∃ i j a b, i < n ∧ j < n ∧ a < n ^ (k + 1) ∧ b < n ^ (k + 1) ∧ v = lift (n ^ (k + 1)) (i, j) (a, b) := by
  have := big_pow h3 k; rw [Nat.pow_succ n (k + 1)] at h1 h2
  exact ⟨v.1 / n ^ (k + 1), v.2 / n ^ (k + 1), v.1 % n ^ (k + 1), v.2 % n ^ (k + 1), Nat.div_lt_of_lt_mul h1,
    Nat.div_lt_of_lt_mul h2, Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega),
    by obtain ⟨x, y⟩ := v; simp only [lift, Nat.div_add_mod']⟩

theorem cross {L n i j i' j' a b a' b' : Nat} (hi' : i' < n) (hj' : j' < n)
    (ha : a < L) (hb : b < L) (ha' : a' < L) (hb' : b' < L)
    (h : Adj (lift L (i, j) (a, b)) (lift L (i', j') (a', b'))) (hne : (i, j) ≠ (i', j')) :
    ∃ q < 4, nb n (i, j) q = some (i', j') ∧ onSide L q (a, b) ∧ onSide L (opp q) (a', b') ∧
      (q % 2 = 0 → b = b') ∧ (q % 2 = 1 → a = a') := by
  simp only [Adj, lift] at h
  rcases h with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
  · have := blk_eq ha ha' h1; have := blk_succ hb hb' h2; exact ⟨1, by simp [nb, onSide, opp]; grind⟩
  · have := blk_eq ha ha' h1; have := blk_succ hb' hb h2; exact ⟨3, by simp [nb, onSide, opp]; grind⟩
  · have := blk_eq hb hb' h1; have := blk_succ ha ha' h2; exact ⟨2, by simp [nb, onSide, opp]; grind⟩
  · have := blk_eq hb hb' h1; have := blk_succ ha' ha h2; exact ⟨0, by simp [nb, onSide, opp]; grind⟩

theorem facing {L n : Nat} (hL : 1 ≤ L) {ij ij' : Nat × Nat} {q : Nat} (hq : q < 4) (h : nb n ij q = some ij') :
    Adj (lift L ij' (port L (opp q))) (lift L ij (port L q)) := by
  obtain ⟨i, j⟩ := ij; have := Nat.le_mul_of_pos_left (n := i) L; have := Nat.le_mul_of_pos_left (n := j) L
  match q, hq, h with
  | 0, _, h | 1, _, h | 2, _, h | 3, _, h =>
    simp only [nb] at h; split at h <;> cases h
    all_goals simp [lift, port, opp, Adj, Nat.add_mul, Nat.sub_mul]; grind

theorem nb_lt {n i j q ij'} (hi : i < n) (hj : j < n) (h : nb n (i, j) q = some ij') : ij'.1 < n ∧ ij'.2 < n := by
  unfold nb at h; split at h <;> split at h <;> cases h <;> simp <;> omega

theorem side_port {L q r : Nat} (hL : 3 ≤ L) (hq : q < 4) (hr : r < 4) (h : onSide L q (port L r)) : r = q := by
  obtain rfl | rfl | rfl | rfl : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
  all_goals obtain rfl | rfl | rfl | rfl : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  all_goals simp [onSide, port] at h ⊢ <;> omega

theorem port_lt {L q : Nat} (hL : 1 ≤ L) : (port L q).1 < L ∧ (port L q).2 < L := by
  unfold port; split <;> simp <;> omega

theorem port_big {n k q : Nat} (hn : n % 2 = 1) (hq : q < 4) :
    port (n ^ (k + 1 + 1)) q = lift (n ^ (k + 1)) (port n q) (port (n ^ (k + 1)) q) := by
  have hL : n ^ (k + 1) % 2 = 1 := by rw [Nat.pow_mod, hn, Nat.one_pow]
  rw [Nat.pow_succ n (k + 1)]; generalize n ^ (k + 1) = L at *
  obtain ⟨c, rfl⟩ : ∃ c, n = 2 * c + 1 := ⟨n / 2, by omega⟩
  have e : L * (2 * c + 1) = 2 * (c * L) + L := by grind
  have h1 : (2 * c + 1) / 2 = c := by omega
  obtain rfl | rfl | rfl | rfl : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
  all_goals simp [port, lift, e, h1, Nat.mul_assoc]; omega

theorem side_lift {n k q i j a b : Nat} (h3 : 3 ≤ n) (hi : i < n) (hj : j < n) (ha : a < n ^ (k + 1))
    (hb : b < n ^ (k + 1)) (hq : q < 4) (h : onSide (n ^ (k + 1 + 1)) q (lift (n ^ (k + 1)) (i, j) (a, b))) :
    onSide n q (i, j) ∧ onSide (n ^ (k + 1)) q (a, b) := by
  have hL := big_pow h3 k; rw [Nat.pow_succ n (k + 1)] at h; generalize n ^ (k + 1) = L at *
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have e : L * (m + 1) = m * L + (L - 1) + 1 := by rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm]; omega
  match q, hq with
  | 0, _ | 3, _ => simp only [onSide, lift, Nat.add_eq_zero_iff, Nat.mul_eq_zero] at h ⊢; omega
  | 1, _ => simp only [onSide, lift, e] at h ⊢; have := blk_eq hb (by omega : L - 1 < L) (by omega : j * L + b = m * L + (L - 1)); omega
  | 2, _ => simp only [onSide, lift, e] at h ⊢; have := blk_eq ha (by omega : L - 1 < L) (by omega : i * L + a = m * L + (L - 1)); omega

theorem ok_range {rs n k X v} (h : ok rs n k X v = true) : v.1 < n ^ (k + 1) ∧ v.2 < n ^ (k + 1) := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at h; exact ⟨h.1.1, h.1.2⟩

theorem ok_lift {rs n k X i j} {a : Nat × Nat} (hi : i < n) (hj : j < n) (ha : a.1 < n ^ (k + 1)) (hb : a.2 < n ^ (k + 1)) :
    ok rs n (k + 1) X (lift (n ^ (k + 1)) (i, j) a) = ok rs n k (tmplAt rs X i j) a := by
  simp only [ok, lift, opn, (dm ha).1, (dm ha).2, (dm hb).1, (dm hb).2, lt_blk hi ha, lt_blk hj hb, ha, hb,
    decide_true, Bool.true_and]

theorem lift_walk {rs n k X i j} (hi : i < n) (hj : j < n) {a b m} (w : Walk (ok rs n k (tmplAt rs X i j)) a b m) :
    Walk (ok rs n (k + 1) X) (lift (n ^ (k + 1)) (i, j) a) (lift (n ^ (k + 1)) (i, j) b) m := by
  have hf : ∀ v, ok rs n k (tmplAt rs X i j) v → ok rs n (k + 1) X (lift (n ^ (k + 1)) (i, j) v) := fun v hv => by
    rw [ok_lift hi hj (ok_range hv).1 (ok_range hv).2]; exact hv
  induction w with
  | nil => exact .nil _
  | step _ hb hc hbc ih => exact .step ih (hf _ hb) (hf _ hc) (by simp only [Adj, lift] at hbc ⊢; omega)

/-! ## Distances by levels

For each room `X`, level `k` and source `s` (a doorway `0..3`, or `4`: the whole west side), `psi` labels
the cells of the level-`k` block of `X` with their distance from the source inside the block. Level 0
is a breadth-first search; level `k + 1` combines the labels of the sub-blocks with `B`, distances from
the source to the doorways of each sub-block. All of it is only computed at the doorways; checks then
make it exact everywhere (`Good`). -/

structure Lvl where
  B : HashMap (Char × Nat) (Array (Option Nat)) := {}
  M : HashMap (Char × Nat × Nat) Nat := {}
deriving Inhabited

/-- From source `s`, distance to doorway `q` of sub-block `ij`. -/
def Lvl.b (l : Lvl) (n : Nat) (X : Char) (s : Nat) (ij : Nat × Nat) (q : Nat) : Option Nat :=
  ((l.B[(X, s)]?).bind fun a => a[(ij.1 * n + ij.2) * 4 + q]?).join
/-- From source `s`, distance to doorway `q` of the block. -/
def Lvl.m (l : Lvl) (X : Char) (s q : Nat) : Option Nat := l.M[(X, s, q)]?
/-- Is doorway `q` of the level-`k` block of `Y` open? (It is that of the middle sub-block on that side.) -/
def door (rs : HashMap Char Room) (n : Nat) : Nat → Char → Nat → Bool
  | 0, Y, q => ok rs n 0 Y (port (n ^ (0 + 1)) q)
  | k + 1, Y, q => door rs n k (tmplAt rs Y (port n q).1 (port n q).2) q

theorem door_eq {rs n q} (hn : n % 2 = 1) (h3 : 3 ≤ n) (hq : q < 4) :
    ∀ k Y, door rs n k Y q = ok rs n k Y (port (n ^ (k + 1)) q)
  | 0, _ => rfl
  | k + 1, Y => by
    have hpn := port_lt (L := n) (q := q) (by omega)
    have hpL := port_lt (L := n ^ (k + 1)) (q := q) (by have := big_pow h3 k; omega)
    rw [door, door_eq hn h3 hq k, port_big hn hq, ok_lift hpn.1 hpn.2 hpL.1 hpL.2]

/-- Where a walk from source `s` may start: its doorway, or (`s = 4`) any open cell on the west side. -/
def Start (ok : Nat × Nat → Bool) (L s : Nat) (a : Nat × Nat) : Prop :=
  if s < 4 then a = port L s else a.2 = 0 ∧ a.1 < L ∧ ok a = true

/-- The cells a walk from source `s` may start on. -/
def seeds (ok : Nat × Nat → Bool) (L s : Nat) : List (Nat × Nat) :=
  if s < 4 then [port L s] else ((List.range L).map (·, 0)).filter ok

theorem mem_seeds {ok L s a} : a ∈ seeds ok L s ↔ Start ok L s a := by
  obtain ⟨x, y⟩ := a; unfold seeds Start; split <;> simp; grind

def dist0 (rs : HashMap Char Room) (n : Nat) (X : Char) (s : Nat) : HashMap (Nat × Nat) Nat :=
  bfs (ok rs n 0 X) (n ^ (0 + 1)) (fun _ h => ok_range h) (seeds (ok rs n 0 X) (n ^ (0 + 1)) s)

/-- The best way into a sub-block in column `j`: straight from the west side (`f 4`, for source 4 in
the first column only), or through its doorway `q`, reached at `b q`, then `f q` more. -/
def comb (s j : Nat) (b f : Nat → Option Nat) : Option Nat :=
  ominL ((if s = 4 ∧ j = 0 then f 4 else none) :: (List.range 4).map fun q => oadd (b q) (f q))

theorem comb_some {s j b f y} (h : comb s j b f = some y) :
    (s = 4 ∧ j = 0 ∧ f 4 = some y) ∨ ∃ q < 4, ∃ x z, b q = some x ∧ f q = some z ∧ y = x + z := by
  have := ominL_mem h; simp only [List.mem_cons, List.mem_map, List.mem_range, oadd_eq] at this; grind

theorem comb_le {s j b f y z} (h : (s = 4 ∧ j = 0 ∧ f 4 = some y) ∨ ∃ q < 4, ∃ x w, b q = some x ∧ f q = some w ∧ y = x + w)
    (hz : y ≤ z) : ∃ c, comb s j b f = some c ∧ c ≤ z := by
  refine (ominL_le (a := y) ?_).imp fun c h => ⟨h.1, by omega⟩
  simp only [List.mem_cons, List.mem_map, List.mem_range, oadd_eq]; grind

theorem eq_some_zero {o : Option Nat} : (∃ c, o = some c ∧ c ≤ 0) → o = some 0
  | ⟨c, h, hc⟩ => by rw [h, Nat.le_zero.1 hc]

theorem comb_congr {s j b f g} (h : ∀ t < 5, f t = g t) : comb s j b f = comb s j b g := by
  simp only [comb, h 4 (by omega)]; congr 2; exact List.map_congr_left fun q hq => by rw [h q (by simp at hq; omega)]

def psi (rs : HashMap Char Room) (n : Nat) (ls : Nat → Lvl) : Nat → Char → Nat → Nat × Nat → Option Nat
  | 0, X, s, v => (dist0 rs n X s)[v]?
  | k + 1, X, s, v => comb s (v.2 / n ^ (k + 1)) ((ls (k + 1)).b n X s (v.1 / n ^ (k + 1), v.2 / n ^ (k + 1))) fun t =>
      psi rs n ls k (tmplAt rs X (v.1 / n ^ (k + 1)) (v.2 / n ^ (k + 1))) t (v.1 % n ^ (k + 1), v.2 % n ^ (k + 1))

/-- `ψ` is the exact distance from source `s` within a block of width `L`, `none` on doorless
sides, and `M` gives its values at the four doorways. -/
structure Good (ok : Nat × Nat → Bool) (L s : Nat) (ψ : Nat × Nat → Option Nat) (M : Nat → Option Nat) : Prop where
  lip : Lip ok ψ
  real : ∀ v d, v.1 < L → v.2 < L → ψ v = some d → ∃ a, Start ok L s a ∧ Walk ok a v d
  src0 : ∀ a, Start ok L s a → ok a → ψ a = some 0
  dead : ∀ e q, q < 4 → e.1 < L → e.2 < L → onSide L q e → (∀ r < 4, e ≠ port L r) → ¬(s = 4 ∧ e.2 = 0) → ψ e = none
  mat : ∀ q < 4, ψ (port L q) = M q

/-- Decide a conjunction of bounded quantifiers piece by piece. -/
macro "dec" : tactic => `(tactic| ((repeat' (first | refine @instDecidableAnd _ _ ?_ ?_ | refine @Nat.decidableBallLT _ _ fun _ _ => ?_)); all_goals infer_instance))

/-- Level 0 (a breadth-first search) is exact by `bfs_spec`; check that doorless sides get no
label and read off the doorway labels. -/
def Check0 (n : Nat) (d : HashMap (Nat × Nat) Nat) (M : Nat → Option Nat) (s : Nat) : Prop :=
  (∀ r < n, ∀ c < n, ∀ q < 4, onSide n q (r, c) → (∀ p < 4, (r, c) ≠ port n p) → ¬(s = 4 ∧ c = 0) → d[(r, c)]? = none) ∧
  ∀ q < 4, M q = d[port n q]?

instance (n d M s) : Decidable (Check0 n d M s) := by unfold Check0; dec

theorem good0 {rs : HashMap Char Room} {n X s ls} (hc : Check0 (n ^ (0 + 1)) (dist0 rs n X s) ((ls 0 : Lvl).m X s) s) :
    Good (ok rs n 0 X) (n ^ (0 + 1)) s (psi rs n ls 0 X s) ((ls 0).m X s) := by
  obtain ⟨h0, hl, hr⟩ := bfs_spec (ok rs n 0 X) (n ^ (0 + 1)) (fun _ h => ok_range h) (seeds (ok rs n 0 X) (n ^ (0 + 1)) s)
  refine ⟨hl, fun v d _ _ h => ?_, fun a ha _ => h0 a (mem_seeds.2 ha), fun e q hq h1 h2 hs hp hw =>
    hc.1 e.1 h1 e.2 h2 q hq hs hp hw, fun q hq => (hc.2 q hq).symm⟩
  obtain ⟨a, ha, w⟩ := hr v d h; exact ⟨a, mem_seeds.1 ha, w⟩

/-- The label at doorway `q` of sub-block `ij`, from the doorway labels of the level below. -/
def val (rs : HashMap Char Room) (n : Nat) (prev cur : Lvl) (X : Char) (s : Nat) (ij : Nat × Nat) (q : Nat) : Option Nat :=
  comb s ij.2 (cur.b n X s ij) fun t => prev.m (tmplAt rs X ij.1 ij.2) t q

/-- The doorway labels `cur.b` are consistent: the source has label 0; no label is beaten by a step
inside a sub-block or through a doorway; every label is a start, or is reached from a smaller one;
doorless sides get no label, and `cur.m` is read off at the doorways. -/
def StepOK (rs : HashMap Char Room) (n k : Nat) (prev cur : Lvl) (X : Char) (s : Nat) : Prop :=
  (s < 4 → cur.b n X s (port n s) s = some 0) ∧
  (s = 4 → ∀ i < n, ∀ q < 4, ∀ y ∈ prev.m (tmplAt rs X i 0) 4 q, ∃ x ∈ cur.b n X s (i, 0) q, x ≤ y) ∧
  (∀ i < n, ∀ j < n, ∀ q < 4, ∀ r < 4, ∀ x ∈ cur.b n X s (i, j) q, ∀ w ∈ prev.m (tmplAt rs X i j) q r,
    ∃ y ∈ cur.b n X s (i, j) r, y ≤ x + w) ∧
  (∀ i < n, ∀ j < n, ∀ q < 4, ∀ x ∈ cur.b n X s (i, j) q, ∀ ij' ∈ nb n (i, j) q, door rs n k (tmplAt rs X i j) q →
    door rs n k (tmplAt rs X ij'.1 ij'.2) (opp q) → ∃ y ∈ cur.b n X s ij' (opp q), y ≤ x + 1) ∧
  (∀ i < n, ∀ j < n, ∀ q < 4, ∀ d ∈ cur.b n X s (i, j) q, (s < 4 ∧ (i, j) = port n s ∧ q = s ∧ d = 0) ∨
    (s = 4 ∧ j = 0 ∧ prev.m (tmplAt rs X i j) 4 q = some d) ∨
    (∃ r < 4, ∃ d' ∈ cur.b n X s (i, j) r, ∃ w ∈ prev.m (tmplAt rs X i j) r q, d' < d ∧ d' + w = d) ∨
    (∃ ij' ∈ nb n (i, j) q, door rs n k (tmplAt rs X i j) q ∧ door rs n k (tmplAt rs X ij'.1 ij'.2) (opp q) ∧
      cur.b n X s ij' (opp q) = some (d - 1) ∧ 0 < d)) ∧
  (∀ i < n, ∀ j < n, ∀ q < 4, onSide n q (i, j) → (i, j) ≠ port n q → ¬(s = 4 ∧ q = 3) →
    val rs n prev cur X s (i, j) q = none) ∧
  (∀ q < 4, cur.m X s q = val rs n prev cur X s (port n q) q)

instance (rs n k prev cur X s) : Decidable (StepOK rs n k prev cur X s) := by unfold StepOK; dec

theorem psi_lift {rs : HashMap Char Room} {n ls k X s i j} {a : Nat × Nat} (ha : a.1 < n ^ (k + 1)) (hb : a.2 < n ^ (k + 1)) :
    psi rs n ls (k + 1) X s (lift (n ^ (k + 1)) (i, j) a) =
      comb s j ((ls (k + 1)).b n X s (i, j)) fun t => psi rs n ls k (tmplAt rs X i j) t a := by
  simp only [psi, lift, (dm ha).1, (dm ha).2, (dm hb).1, (dm hb).2]

/-- A walk from the west side of a sub-block in the first column starts on the west side of the block. -/
theorem west_lift {rs : HashMap Char Room} {n k X i a v d} (hi : i < n) (hn : 0 < n)
    (ha : Start (ok rs n k (tmplAt rs X i 0)) (n ^ (k + 1)) 4 a) (w : Walk (ok rs n k (tmplAt rs X i 0)) a v d) :
    ∃ a, Start (ok rs n (k + 1) X) (n ^ (k + 1 + 1)) 4 a ∧ Walk (ok rs n (k + 1) X) a (lift (n ^ (k + 1)) (i, 0) v) d := by
  simp only [Start, Nat.lt_irrefl, ↓reduceIte] at ha ⊢
  exact ⟨_, ⟨by simp [lift, ha.1], lt_blk hi ha.2.1, by rw [ok_lift hi hn ha.2.1 (by omega)]; exact ha.2.2⟩, lift_walk hi hn w⟩

theorem port_opp {L q a b a' b' : Nat} (hq : q < 4) (h : (a, b) = port L q) (h' : onSide L (opp q) (a', b'))
    (hr : q % 2 = 0 → b = b') (hc : q % 2 = 1 → a = a') : (a', b') = port L (opp q) := by
  match q, hq with
  | 0, _ | 1, _ | 2, _ | 3, _ =>
    simp only [port, opp, onSide, Prod.mk.injEq] at h h' ⊢; omega

section StepProof
variable {rs : HashMap Char Room} {n : Nat} {ls : Nat → Lvl} {k : Nat} {X : Char} {s : Nat}
  (hn : n % 2 = 1) (h3 : 3 ≤ n) (hL3 : 3 ≤ n ^ (k + 1))
  (IH : ∀ i < n, ∀ j < n, ∀ t < 5, Good (ok rs n k (tmplAt rs X i j)) (n ^ (k + 1)) t
    (psi rs n ls k (tmplAt rs X i j) t) ((ls k).m (tmplAt rs X i j) t))
  (hc : StepOK rs n k (ls k) (ls (k + 1)) X s)
include hn h3 hL3 IH hc

theorem st_breal : ∀ d i j q, i < n → j < n → q < 4 → (ls (k + 1)).b n X s (i, j) q = some d →
    ∃ a, Start (ok rs n (k + 1) X) (n ^ (k + 1 + 1)) s a ∧
      Walk (ok rs n (k + 1) X) a (lift (n ^ (k + 1)) (i, j) (port (n ^ (k + 1)) q)) d := by
  have pl := fun q => port_lt (L := n ^ (k + 1)) (q := q) (by omega)
  intro d; induction d using Nat.strongRecOn with
  | ind d ihd =>
  intro i j q hi hj hq hb
  rcases hc.2.2.2.2.1 i hi j hj q hq d hb with
    ⟨hs4, hij, rfl, rfl⟩ | ⟨rfl, rfl, hm⟩ | ⟨r, hr, d', h1, w, h2, hlt, rfl⟩ | ⟨ij', hnb, hp1, hp2, h1, hd⟩
  · exact ⟨port (n ^ (k + 1 + 1)) q, by simp [Start, hs4], by rw [port_big hn hq, ← hij]; exact .nil _⟩
  · obtain ⟨a', ha, w⟩ := (IH i hi 0 hj 4 (by omega)).real _ d (pl q).1 (pl q).2 ((IH i hi 0 hj 4 (by omega)).mat q hq ▸ hm)
    exact west_lift hi hj ha w
  · obtain ⟨a, hs, w1⟩ := ihd d' hlt i j r hi hj hr h1
    obtain ⟨a'', hst, w2⟩ := (IH i hi j hj r (by omega)).real _ w (pl q).1 (pl q).2 ((IH i hi j hj r (by omega)).mat q hq ▸ h2)
    simp only [Start, hr, ↓reduceIte] at hst; subst hst
    exact ⟨a, hs, w1.trans (lift_walk hi hj w2)⟩
  · obtain ⟨hi', hj'⟩ := nb_lt hi hj hnb
    have hq' : opp q < 4 := by unfold opp; omega
    obtain ⟨a, hs, w1⟩ := ihd (d - 1) (by omega) ij'.1 ij'.2 (opp q) hi' hj' hq' h1
    rw [door_eq hn h3 hq, ← ok_lift hi hj (pl q).1 (pl q).2] at hp1
    rw [door_eq hn h3 hq', ← ok_lift hi' hj' (pl _).1 (pl _).2] at hp2
    exact ⟨a, hs, Nat.sub_add_cancel hd ▸ .step w1 hp2 hp1 (facing (by omega) hq hnb)⟩

theorem st_src0 (hs5 : s < 5) : ∀ a, Start (ok rs n (k + 1) X) (n ^ (k + 1 + 1)) s a → ok rs n (k + 1) X a →
    psi rs n ls (k + 1) X s a = some 0 := by
  intro a hst hok
  unfold Start at hst; split at hst
  · rename_i hs4; subst hst
    have hpn := port_lt (L := n) (q := s) (by omega); have hpL := port_lt (L := n ^ (k + 1)) (q := s) (by omega)
    rw [port_big hn hs4, ok_lift hpn.1 hpn.2 hpL.1 hpL.2] at hok; rw [port_big hn hs4, psi_lift hpL.1 hpL.2]
    exact eq_some_zero (comb_le (.inr ⟨s, hs4, 0, 0, hc.1 hs4,
      (IH _ hpn.1 _ hpn.2 s (by omega)).src0 _ (by simp [Start, hs4]) hok, rfl⟩) (Nat.le_refl 0))
  · obtain ⟨h0, h1, -⟩ := hst
    obtain ⟨i, j, a1, b1, hi, hj, ha1, hb1, rfl⟩ := decomp h3 h1 (by omega)
    obtain ⟨rfl, rfl⟩ : j = 0 ∧ b1 = 0 := by simp [lift] at h0; exact ⟨(Nat.mul_eq_zero.1 h0.1).resolve_right (by omega), h0.2⟩
    rw [psi_lift ha1 hb1]; rw [ok_lift hi hj ha1 hb1] at hok
    exact eq_some_zero (comb_le (.inl ⟨by omega, rfl, (IH i hi 0 hj 4 (by omega)).src0 _
      (by simp [Start, ha1, hok]) hok⟩) (Nat.le_refl 0))

theorem st_real : ∀ v d, v.1 < n ^ (k + 1 + 1) → v.2 < n ^ (k + 1 + 1) → psi rs n ls (k + 1) X s v = some d →
    ∃ a, Start (ok rs n (k + 1) X) (n ^ (k + 1 + 1)) s a ∧ Walk (ok rs n (k + 1) X) a v d := by
  intro v d h1 h2 h
  obtain ⟨i, j, a, b, hi, hj, ha, hb, rfl⟩ := decomp h3 h1 h2
  rw [psi_lift ha hb] at h
  rcases comb_some h with ⟨rfl, rfl, hψ⟩ | ⟨q, hq, x, y, hx, hy, rfl⟩
  · obtain ⟨a', ha', w⟩ := (IH i hi 0 hj 4 (by omega)).real _ d ha hb hψ
    exact west_lift hi hj ha' w
  · obtain ⟨a0, hs0, w1⟩ := st_breal hn h3 hL3 IH hc x i j q hi hj hq hx
    obtain ⟨a'', hst, w2⟩ := (IH i hi j hj q (by omega)).real _ y ha hb hy
    simp only [Start, hq, ↓reduceIte] at hst; subst hst
    exact ⟨a0, hs0, w1.trans (lift_walk hi hj w2)⟩

theorem st_lip : Lip (ok rs n (k + 1) X) (psi rs n ls (k + 1) X s) := by
  intro u v x hu hv huv hx
  by_cases hsv : s = 4 ∧ v.2 = 0
  · refine ⟨0, st_src0 hn h3 hL3 IH hc (by omega) v ?_ hv, by omega⟩
    simp only [Start, hsv.1, Nat.lt_irrefl, ↓reduceIte]; exact ⟨hsv.2, (ok_range hv).1, hv⟩
  obtain ⟨i, j, a, b, hi, hj, ha, hb, rfl⟩ := decomp h3 (ok_range hu).1 (ok_range hu).2
  obtain ⟨i', j', a', b', hi', hj', ha', hb', rfl⟩ := decomp h3 (ok_range hv).1 (ok_range hv).2
  rw [ok_lift hi hj ha hb] at hu; rw [ok_lift hi' hj' ha' hb'] at hv
  rw [psi_lift ha hb] at hx; rw [psi_lift ha' hb']
  by_cases same : (i, j) = (i', j')
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    have hab : Adj (a, b) (a', b') := by simp only [Adj, lift] at huv ⊢; omega
    rcases comb_some hx with ⟨hs, hj0, hψ⟩ | ⟨q, hq, z, w, hz, hw, rfl⟩
    · obtain ⟨y, hy, hle⟩ := (IH i hi j hj 4 (by omega)).lip _ _ _ hu hv hab hψ
      exact comb_le (.inl ⟨hs, hj0, hy⟩) (by omega)
    · obtain ⟨y, hy, hle⟩ := (IH i hi j hj q (by omega)).lip _ _ _ hu hv hab hw
      exact comb_le (.inr ⟨q, hq, z, y, hz, hy, rfl⟩) (by omega)
  obtain ⟨q, hq, hnb, hside, hside', hrow, hcol⟩ := cross hi' hj' ha hb ha' hb' huv same
  -- the step leaves sub-block (i, j) through its doorway q, and the label there bounds the sub-block's entry
  have key : (a, b) = port (n ^ (k + 1)) q ∧ ∃ y, (ls (k + 1)).b n X s (i, j) q = some y ∧ y ≤ x := by
    have isport : ∀ t < 5, (t < 4 ∨ b ≠ 0) → ∀ z, psi rs n ls k (tmplAt rs X i j) t (a, b) = some z →
        (a, b) = port (n ^ (k + 1)) q := fun t ht ht' z hz => by
      by_cases hp : ∃ r < 4, (a, b) = port (n ^ (k + 1)) r
      · obtain ⟨r, hr, hp⟩ := hp; rw [hp] at hside ⊢; rw [side_port hL3 hq hr hside]
      · rw [(IH i hi j hj t ht).dead (a, b) q hq ha hb hside (fun r hr h => hp ⟨r, hr, h⟩) (by omega)] at hz
        cases hz
    rcases comb_some hx with ⟨hs, rfl, hψ⟩ | ⟨q', hq', z, w, hz, hw, rfl⟩
    · have hb0 : b ≠ 0 := by
        rintro rfl; refine hsv ⟨hs, ?_⟩
        obtain rfl | rfl | rfl | rfl : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
        all_goals simp [nb, onSide, lift] at hnb hside hrow ⊢; try grind
      have hp := isport 4 (by omega) (.inr hb0) x hψ
      exact ⟨hp, hc.2.1 hs i hi q hq x (by rw [← (IH i hi 0 hj 4 (by omega)).mat q hq, ← hp, hψ]; rfl)⟩
    · have hp := isport q' (by omega) (.inl hq') w hw
      exact ⟨hp, hc.2.2.1 i hi j hj q' hq' q hq z hz w (by rw [← (IH i hi j hj q' (by omega)).mat q hq, ← hp, hw]; rfl)⟩
  obtain ⟨hp, y, hy, hle⟩ := key
  have hq2 : opp q < 4 := by unfold opp; omega
  have hp' := port_opp hq hp hside' hrow hcol
  rw [hp] at hu; rw [hp'] at hv ⊢
  obtain ⟨y', hy', hle'⟩ := hc.2.2.2.1 i hi j hj q hq y hy _ hnb
    ((door_eq hn h3 hq _ _).trans hu) ((door_eq hn h3 hq2 _ _).trans hv)
  exact comb_le (.inr ⟨opp q, hq2, y', 0, hy', (IH i' hi' j' hj' _ (by omega)).src0 _ (by simp [Start, hq2]) hv, rfl⟩)
    (by omega)

theorem st_dead : ∀ e q, q < 4 → e.1 < n ^ (k + 1 + 1) → e.2 < n ^ (k + 1 + 1) → onSide (n ^ (k + 1 + 1)) q e →
    (∀ r < 4, e ≠ port (n ^ (k + 1 + 1)) r) → ¬(s = 4 ∧ e.2 = 0) → psi rs n ls (k + 1) X s e = none := by
  intro e q hq h1 h2 hside hp hs
  obtain ⟨i, j, a, b, hi, hj, ha, hb, rfl⟩ := decomp h3 h1 h2
  obtain ⟨hs1, hs2⟩ := side_lift h3 hi hj ha hb hq hside
  rw [psi_lift ha hb]
  by_cases hport : (a, b) = port (n ^ (k + 1)) q
  · rw [hport, comb_congr fun t ht => (IH i hi j hj t ht).mat q hq]
    refine hc.2.2.2.2.2.1 i hi j hj q hq hs1 (fun h => hp q hq (by rw [hport, port_big hn hq, ← h]))
      fun ⟨h4, h3⟩ => hs ⟨h4, ?_⟩
    subst h3; simp only [onSide] at hs1; simp only [port, Prod.mk.injEq] at hport; simp [lift, hs1, hport.2]
  · have hnp : ∀ r < 4, (a, b) ≠ port (n ^ (k + 1)) r := fun r hr h => by
      have := side_port hL3 hq hr (h ▸ hs2); subst this; exact hport h
    refine Option.eq_none_iff_forall_ne_some.2 fun c h => ?_
    rcases comb_some h with ⟨hs4, rfl, hψ⟩ | ⟨q', hq', z, w, -, hw, -⟩
    · rw [(IH i hi 0 hj 4 (by omega)).dead (a, b) q hq ha hb hs2 hnp (fun h' => hs ⟨hs4, by simp [lift, h'.2]⟩)] at hψ
      cases hψ
    · rw [(IH i hi j hj q' (by omega)).dead (a, b) q hq ha hb hs2 hnp (by omega)] at hw; cases hw

theorem st_mat : ∀ q < 4, psi rs n ls (k + 1) X s (port (n ^ (k + 1 + 1)) q) = (ls (k + 1)).m X s q := by
  intro q hq; have hpn := port_lt (L := n) (q := q) (by omega); have hpL := port_lt (L := n ^ (k + 1)) (q := q) (by omega)
  rw [port_big hn hq, psi_lift hpL.1 hpL.2, comb_congr fun t ht => (IH _ hpn.1 _ hpn.2 t ht).mat q hq,
    hc.2.2.2.2.2.2 q hq]; rfl

theorem step_good (hs5 : s < 5) : Good (ok rs n (k + 1) X) (n ^ (k + 1 + 1)) s (psi rs n ls (k + 1) X s) ((ls (k + 1)).m X s) :=
  ⟨st_lip hn h3 hL3 IH hc, st_real hn h3 hL3 IH hc, st_src0 hn h3 hL3 IH hc hs5, st_dead hn h3 hL3 IH hc,
    st_mat hn h3 hL3 IH hc⟩
end StepProof

/-! ## Computing the doorway tables -/

def names (rs : HashMap Char Room) : List Char := rs.keys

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

def lvl0 (rs : HashMap Char Room) (n : Nat) : Lvl :=
  (names rs).foldl (fun l X =>
    (List.range 5).foldl (fun l s =>
      let d := dist0 rs n X s
      (List.range 4).foldl (fun l q => d[port n q]?.elim l fun x => { l with M := l.M.insert (X, s, q) x }) l) l) {}

def up (rs : HashMap Char Room) (n k : Nat) (prev : Lvl) : Lvl :=
  (names rs).foldl (fun l X =>
    let tm : Array Char := (Array.range (n * n)).map fun c => tmplAt rs X (c / n) (c % n)
    let A := fun i j => tm.getD (i * n + j) ' '
    let adj : Array (List (Nat × Nat)) := (Array.range (n * n * 4)).map fun u =>
      let q := u % 4; let c := u / 4; let i := c / n; let j := c % n
      ((List.range 4).filterMap fun r => (prev.m (A i j) q r).map fun w => (c * 4 + r, w)) ++
      ((nb n (i, j) q).filter fun ij => door rs n k (A i j) q && door rs n k (A ij.1 ij.2) (opp q)).toList.map
        fun ij => ((ij.1 * n + ij.2) * 4 + opp q, 1)
    (List.range 5).foldl (fun l s =>
      let init := if s < 4 then [(((port n s).1 * n + (port n s).2) * 4 + s, 0)] else
        (List.range n).flatMap fun i => (List.range 4).filterMap fun q => (prev.m (A i 0) 4 q).map fun x => (i * n * 4 + q, x)
      let l := { l with B := l.B.insert (X, s) (spfa (n * n * 4) adj init) }
      (List.range 4).foldl (fun l q =>
        (val rs n prev l X s (port n q) q).elim l fun x => { l with M := l.M.insert (X, s, q) x }) l) l) {}

def levels (rs : HashMap Char Room) (n K : Nat) : Array Lvl :=
  (List.range K).foldl (fun acc k => acc.push (up rs n k acc.back!)) #[lvl0 rs n]

/-- Everything the fast path needs, all checked at run time. -/
def Fast (rs : HashMap Char Room) (n : Nat) (ls : Nat → Lvl) (K : Nat) : Prop :=
  n % 2 = 1 ∧ 3 ≤ n ∧ 'T' ∈ names rs ∧
  (∀ X ∈ names rs, ∀ i < n, ∀ j < n, tmplAt rs X i j ∈ names rs) ∧
  (∀ X ∈ names rs, ∀ s < 5, Check0 (n ^ (0 + 1)) (dist0 rs n X s) ((ls 0).m X s) s) ∧
  ∀ k < K, ∀ X ∈ names rs, ∀ s < 5, StepOK rs n k (ls k) (ls (k + 1)) X s

instance (rs n ls K) : Decidable (Fast rs n ls K) := by unfold Fast; dec

theorem good_all {rs n ls K} (h : Fast rs n ls K) : ∀ k ≤ K, ∀ X ∈ names rs, ∀ s < 5,
    Good (ok rs n k X) (n ^ (k + 1)) s (psi rs n ls k X s) ((ls k).m X s) := by
  obtain ⟨hn, h3, -, hT, h0, hK⟩ := h
  intro k; induction k with
  | zero => intro _ X hX s hs; exact good0 (h0 X hX s hs)
  | succ k ih =>
    intro hk X hX s hs
    exact step_good hn h3 (big_pow h3 k) (fun i hi j hj => ih (by omega) _ (hT X hX i hi j hj)) (hK k (by omega) X hX s hs) hs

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
def slow (rs : HashMap Char Room) (n k : Nat) :
    PSum {m // Fewest (ok rs n k 'T') (n ^ (k + 1)) m} (∀ m, ¬ Fewest (ok rs n k 'T') (n ^ (k + 1)) m) :=
  let ok' := ok rs n k 'T'
  let L := n ^ (k + 1)
  let d := bfs ok' L (fun _ h => ok_range h) (seeds ok' L 4)
  have spec := bfs_spec ok' L (fun _ h => ok_range h) (seeds ok' L 4)
  answerOf (fun _ h => ok_range h) (d[·]?) spec.2.1 (fun a ha _ => spec.1 a (mem_seeds.2 ha))
    (fun t y _ _ h => by obtain ⟨a, ha, w⟩ := spec.2.2 t y h; exact ⟨a, mem_seeds.1 ha, w⟩)
    (ominL ((List.range L).map fun r => d[(r, L - 1)]?))
    (fun m h => by obtain ⟨r, hr, h⟩ := List.mem_map.1 (ominL_mem h); simp at hr; exact ⟨(r, L - 1), by simp; omega, hr, h⟩)
    (fun t y ht hok h => ominL_le (List.mem_map.2 ⟨t.1, List.mem_range.2 (ok_range hok).1,
      by rw [show (t.1, L - 1) = t from Prod.ext rfl (by omega)]; exact h⟩))

def solveN (rs : HashMap Char Room) (n k : Nat) :
    PSum {m // Fewest (ok rs n k 'T') (n ^ (k + 1)) m} (∀ m, ¬ Fewest (ok rs n k 'T') (n ^ (k + 1)) m) :=
  let lv := levels rs n k
  let ls := fun j => lv[j]!
  if h : Fast rs n ls k then
    have hg := good_all h k (Nat.le_refl _) 'T' h.2.2.1 4 (by omega)
    have hL3 := big_pow h.2.1 k
    answerOf (fun _ h => ok_range h) (psi rs n ls k 'T' 4) hg.lip hg.src0 hg.real ((ls k).m 'T' 4 1)
      (fun _ h => ⟨port (n ^ (k + 1)) 1, by simp [port]; omega, by simp [port]; omega, by rw [hg.mat 1 (by omega), h]⟩)
      (fun t y ht hok h => by
        by_cases hp : ∃ r < 4, t = port (n ^ (k + 1)) r
        · obtain ⟨r, hr, rfl⟩ := hp; obtain rfl := side_port hL3 (by omega : 1 < 4) hr ht
          exact ⟨y, (hg.mat 1 (by omega)).symm.trans h, Nat.le_refl _⟩
        · rw [hg.dead t 1 (by omega) (ok_range hok).1 (ok_range hok).2 ht (fun r hr e => hp ⟨r, hr, e⟩) (by omega)] at h
          cases h)
  else slow rs n k

/-- Fewest steps across the workshop after `k - 1` recursive expansions (the puzzle has `k = 9`). -/
def solve (rs : HashMap Char Room) (k : Nat) :
    PSum {m // Fewest (ok rs (size rs) k 'T') (size rs ^ (k + 1)) m}
      (∀ m, ¬ Fewest (ok rs (size rs) k 'T') (size rs ^ (k + 1)) m) := solveN rs (size rs) k

def show' {P : Nat → Prop} {β} : PSum {m // P m} β → String
  | .inl ⟨m, _⟩ => toString m
  | .inr _ => "none"

def ex := "Room \"T\":\n\n92tt9\n2929t\nTTt2T\nttt29\n99t9t\n\n##.##\n##..#\n..#..\n#...#\n##.##\n\n\nRoom \"t\":\n\nt9tt9\n9t2tt\nt9t9t\ntt22t\n9tt29\n\n##.##\n##..#\n..#..\n#..##\n##.##\n\n\nRoom \"9\":\n\n92229\nttt9t\nt2ttt\nt9t29\n9tt9t\n\n##.##\n###.#\n..#..\n#.###\n##.##\n\n\nRoom \"2\":\n\n92299\n222t2\n222t2\n9t222\n29229\n\n##.##\n#..##\n..#..\n##..#\n##.##"
#guard show' (solve (parse ex) 1) == "40"
#guard show' (solve (parse ex) 2) == "222"

def main : IO Unit := do
  let rs := parse (← IO.FS.readFile "day12/12.txt")
  IO.println s!"{show' (solve rs 9)} -"
