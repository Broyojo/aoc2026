import Std.Data.HashMap
import Std.Data.HashSet
import Aoc
open Aoc

/-! Day 9: damaged traces on a grid. Part 1: total print time of the traces that can be deduced.
Part 2: of the full repair into one closed loop.
Spec: `arms`, `Allowed`, `Excl`, `Known`, `value`, `Total`, `Reach`, `Valid`, `Repair`, and the types of
`solve`, `solve2`. -/

def shapes : List Char := ['|', '-', 'F', '7', 'L', 'J']
def dirs : List (Int × Int) := [(-1, 0), (1, 0), (0, -1), (0, 1)]

/-- The directions (row, column) a trace connects to. -/
def arms : Char → List (Int × Int)
  | '|' => [(-1, 0), (1, 0)] | '-' => [(0, -1), (0, 1)] | 'F' => [(1, 0), (0, 1)]
  | '7' => [(1, 0), (0, -1)] | 'L' => [(-1, 0), (0, 1)] | 'J' => [(-1, 0), (0, -1)] | _ => []

def cost : Char → Nat
  | '|' => 2 | '-' => 3 | 'F' => 5 | '7' => 7 | 'L' => 11 | 'J' => 13 | _ => 0

def mv (p d : Int × Int) : Int × Int := (p.1 + d.1, p.2 + d.2)
def neg (d : Int × Int) : Int × Int := (-d.1, -d.2)

/-- On the board and not an obstruction. -/
def isOpen (g : Grid) (p : Int × Int) : Bool := (g.getI? p).any (· != '#')

/-- `s` is a trace that fits what the sketch shows at `p` (damaged, or exactly `s`). -/
def Allowed (g : Grid) (p : Int × Int) (s : Char) : Prop :=
  s ∈ shapes ∧ (g.getI? p = some '.' ∨ g.getI? p = some s)

/-- Shape `s` is ruled out at `p`: it connects towards an edge or obstruction, or towards a tile
whose every shape left (that it could still be) disagrees about that connection. -/
inductive Excl (g : Grid) : Int × Int → Char → Prop
  | wall {p s d} : d ∈ dirs → d ∈ arms s → isOpen g (mv p d) = false → Excl g p s
  | nbr {p s d} : d ∈ dirs → isOpen g (mv p d) = true →
      (∀ t, Allowed g (mv p d) t → (neg d ∈ arms t ↔ d ∈ arms s) → Excl g (mv p d) t) → Excl g p s

/-- The shape at `p` is deduced to be `s`: every other shape is ruled out, and `s` is not. -/
def Known (g : Grid) (p : Int × Int) (s : Char) : Prop :=
  Allowed g p s ∧ ¬ Excl g p s ∧ ∀ t, Allowed g p t → t ≠ s → Excl g p t

/-- The open tiles. -/
abbrev cells (g : Grid) := g.cells (· != '#')

/-- Print time with `f` giving the deduced shapes: base time × (1 + row + 1000 × column). -/
def value (g : Grid) (f : Int × Int → Option Char) : Nat :=
  ((cells g).map fun p => match f p with
    | some s => cost s * (1 + p.1.toNat + 1000 * p.2.toNat) | none => 0).sum

def Total (g : Grid) (v : Nat) : Prop :=
  ∃ f, (∀ p ∈ cells g, ∀ s, f p = some s ↔ Known g p s) ∧ v = value g f

theorem Total.unique {g v w} (h : Total g v) (h' : Total g w) : v = w := by
  obtain ⟨f, hf, rfl⟩ := h; obtain ⟨f', hf', rfl⟩ := h'
  have known : ∀ {p s s'}, Known g p s → Known g p s' → s = s' := fun h h' =>
    Classical.byContradiction fun e => h.2.1 (h'.2.2 _ h.1 e)
  refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
  have : f p = f' p := by
    cases e : f p <;> cases e' : f' p
    · rfl
    · exact absurd ((hf p hp _).2 ((hf' p hp _).1 e')) (by simp [e])
    · exact absurd ((hf' p hp _).2 ((hf p hp _).1 e)) (by simp [e'])
    · rw [known ((hf p hp _).1 e) ((hf' p hp _).1 e')]
  rw [this]

/-- Following connections of `f` from `p` reaches `q`. -/
inductive Reach (f : Int × Int → Char) : Int × Int → Int × Int → Prop
  | refl p : Reach f p p
  | step {p q d} : d ∈ arms (f p) → Reach f (mv p d) q → Reach f p q

/-- A full repair `f`: every open tile gets a trace fitting the sketch, neighbours agree on every
connection (none points off the board or into an obstruction), and all are connected. As every
trace has two ends, that is one closed loop. -/
def Valid (g : Grid) (f : Int × Int → Char) : Prop :=
  (∀ p ∈ cells g, Allowed g p (f p) ∧
    ∀ d ∈ dirs, (d ∈ arms (f p) ↔ isOpen g (mv p d) = true ∧ neg d ∈ arms (f (mv p d)))) ∧
  ∀ p ∈ cells g, ∀ q ∈ cells g, Reach f p q

/-- The board can be repaired, and every repair takes `v` to print. -/
def Repair (g : Grid) (v : Nat) : Prop := (∃ f, Valid g f) ∧ ∀ f, Valid g f → value g (some ∘ f) = v

theorem Repair.unique {g v w} (h : Repair g v) (h' : Repair g w) : v = w := by
  obtain ⟨⟨f, hf⟩, hv⟩ := h; rw [← hv f hf, h'.2 f hf]

/-! Shape lists per tile (the shapes not yet ruled out), narrowed by a worklist. -/

abbrev Pos := Int × Int
abbrev St := Std.HashMap Pos (List Char)

def dom0 (g : Grid) (p : Pos) : List Char :=
  ((g.getI? p).map fun ch => shapes.filter fun s => ch == '.' || ch == s).getD []

def look (g : Grid) (st : St) (p : Pos) : List Char := st.getD p (dom0 g p)

theorem look_ins (g st p x q) : look g (st.insert p x) q = if p = q then x else look g st q := by
  simp [look, Std.HashMap.getD_insert]

theorem allowed_dom0 {g p s} : s ∈ dom0 g p ↔ Allowed g p s := by
  unfold dom0 Allowed; cases e : g.getI? p <;> simp

theorem cell_iff {g p} : p ∈ cells g ↔ isOpen g p = true := Grid.mem_cells ..

theorem cell_of_allowed {g p s} (h : Allowed g p s) : p ∈ cells g := by
  rw [cell_iff, isOpen]; rcases h with ⟨hs, e | e⟩ <;> rw [e]
  all_goals (simp only [shapes, List.mem_cons, List.not_mem_nil, or_false] at hs
             rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)

/-- Each neighbour still has a shape agreeing with `s` (or is a wall and `s` doesn't point there). -/
def ok (g : Grid) (st : St) (p : Pos) (s : Char) : Bool := dirs.all fun d =>
  if isOpen g (mv p d) then (look g st (mv p d)).any fun t => decide (neg d ∈ arms t) == decide (d ∈ arms s)
  else !decide (d ∈ arms s)

def I (g : Grid) (st : St) : Prop := ∀ p, (look g st p).Sublist (dom0 g p)

theorem cell_of_look {g st p s} (hI : I g st) (h : s ∈ look g st p) : p ∈ cells g :=
  cell_of_allowed (allowed_dom0.1 ((hI p).subset h))

theorem mv_back {p d} (hd : d ∈ dirs) : neg d ∈ dirs ∧ mv (mv p d) (neg d) = p := by
  simp only [dirs, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl <;> simp [mv, neg, dirs, Prod.ext_iff] <;> omega
theorem arms_dirs {s d} (h : d ∈ arms s) : d ∈ dirs := by
  unfold arms at h; split at h <;> simp [dirs] at h ⊢ <;> rcases h with rfl | rfl <;> simp

/-- Changing tile `p` doesn't change `ok` anywhere except next to `p`. -/
theorem ok_ins {g st p x r s} (hr : r ∉ dirs.map (mv p)) : ok g (st.insert p x) r s = ok g st r s := by
  unfold ok; rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  refine forall_congr' fun d => imp_congr_right fun hd => ?_
  have : p ≠ mv r d := fun e => hr (List.mem_map.2 ⟨neg d, (mv_back (p := r) hd).1, by rw [e]; exact (mv_back hd).2⟩)
  simp [look_ins, this]

def size (g : Grid) (st : St) : Nat := ((cells g).map fun p => (look g st p).length).sum

theorem sum_le {α} (l : List α) (f g : α → Nat) (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons]; have := h a (by simp); have := ih fun y hy => h y (by simp [hy]); omega

theorem sum_lt {α} (l : List α) (f g : α → Nat) (h : ∀ x ∈ l, f x ≤ g x) (h' : ∃ x ∈ l, f x < g x) :
    (l.map f).sum < (l.map g).sum := by
  induction l with
  | nil => simp at h'
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have := h a (by simp); rcases h' with ⟨x, hx, hlt⟩; rcases List.mem_cons.1 hx with rfl | hx
    · have := sum_le l f g fun y hy => h y (by simp [hy]); omega
    · have := ih (fun y hy => h y (by simp [hy])) ⟨x, hx, hlt⟩; omega

theorem size_le {g st p x} (h : x.length ≤ (look g st p).length) : size g (st.insert p x) ≤ size g st :=
  sum_le _ _ _ fun q _ => by rw [look_ins]; split <;> simp_all

theorem size_lt {g st p x} (hp : p ∈ cells g) (h : x.length < (look g st p).length) : size g (st.insert p x) < size g st :=
  sum_lt _ _ _ (fun q _ => by rw [look_ins]; split <;> simp_all; omega) ⟨p, hp, by simp [look_ins, h]⟩

def Closed (g : Grid) (st : St) : Prop := ∀ p ∈ cells g, ∀ s ∈ look g st p, ok g st p s = true

/-- Narrow tiles from the worklist `q` until every tile is `ok`. Any property `P` kept by one narrowing
holds at the end. Also returns the changed tiles. -/
def prop (g : Grid) (P : St → Prop) (hP : ∀ st p, P st → P (st.insert p ((look g st p).filter (ok g st p))))
    (st : St) (q ch : List Pos) (hI : I g st) (h : P st) (hc : ∀ p ∈ cells g, p ∉ q → ∀ s ∈ look g st p, ok g st p s) :
    {r : St × List Pos // I g r.1 ∧ P r.1 ∧ Closed g r.1} :=
  match q with
  | [] => ⟨(st, ch), hI, h, fun p hp => hc p hp (by simp)⟩
  | p :: q =>
    if hx : ((look g st p).filter (ok g st p)).length < (look g st p).length then
      prop g P hP (st.insert p ((look g st p).filter (ok g st p))) (dirs.map (mv p) ++ q) (p :: ch)
        (fun r => by
          rw [look_ins]; split
          · subst_vars; exact List.filter_sublist.trans (hI _)
          · exact hI r)
        (hP st p h) fun r hr hq s hs => by
          simp only [List.mem_append, not_or] at hq; rw [ok_ins hq.1]; rw [look_ins] at hs; split at hs
          · subst_vars; exact (List.mem_filter.1 hs).2
          · exact hc r hr (by simp [Ne.symm ‹_›, hq.2]) s hs
    else prop g P hP st q ch hI h fun r hr hq s hs => by
      by_cases e : r = p
      · subst e; exact Classical.byContradiction fun hn => hx (List.length_filter_lt_length_iff_exists.2 ⟨s, hs, by simpa using hn⟩)
      · exact hc r hr (by simp [e, hq]) s hs
termination_by (size g st, q.length)
decreasing_by
  · obtain ⟨s, hs, -⟩ := List.length_filter_lt_length_iff_exists.1 hx
    exact Prod.Lex.left _ _ (size_lt (cell_of_look hI hs) hx)
  · exact Prod.Lex.right _ (by simp)

/-! Part 1: what the worklist leaves is exactly what `Excl` doesn't rule out. -/

def Good (g : Grid) (st : St) : Prop := ∀ p s, Allowed g p s → s ∉ look g st p → Excl g p s

theorem good_step {g st} (h : Good g st) (p) : Good g (st.insert p ((look g st p).filter (ok g st p))) := by
  intro r s hs hn; rw [look_ins] at hn; split at hn
  · subst_vars; by_cases hm : s ∈ look g st r
    · have : ok g st r s = false := by simpa [hm] using hn
      unfold ok at this; obtain ⟨d, hd, hf⟩ := List.all_eq_false.1 this; simp only [Bool.not_eq_true] at hf
      split at hf
      · exact .nbr hd ‹_› fun t ht ha => h _ t ht fun tm => by
          simp only [List.any_eq_false] at hf; exact hf t tm (by simpa using ha)
      · exact .wall hd (by simpa using hf) (by simpa using ‹¬isOpen g (mv r d) = true›)
    · exact h r s hs hm
  · exact h r s hs hn

theorem complete {g st} (hI : I g st) (cl : Closed g st) {p s} (h : Excl g p s) : s ∉ look g st p := by
  induction h with
  | @wall p s d hd ha ho => intro hs; have := List.all_eq_true.1 (cl p (cell_of_look hI hs) s hs) d hd; simp_all
  | @nbr p s d hd ho _ ih =>
    intro hs; have := List.all_eq_true.1 (cl p (cell_of_look hI hs) s hs) d hd
    simp only [ho, ite_true, List.any_eq_true] at this
    obtain ⟨t, ht, ha⟩ := this; exact ih t (allowed_dom0.1 ((hI _).subset ht)) (by simpa using ha) ht

theorem single {l : List Char} {s} (hn : l.Nodup) (hs : s ∈ l) (h : ∀ x ∈ l, x = s) : l = [s] := by
  match l, hn with
  | [], _ => simp at hs
  | [a], _ => simp_all
  | a :: b :: l, hn => have := h a (by simp); have := h b (by simp); simp_all

theorem nodup_look {g st} (hI : I g st) (p) : (look g st p).Nodup :=
  (hI p).nodup (by unfold dom0; cases g.getI? p <;> simp <;> exact List.filter_sublist.nodup (by decide))

/-- Valid repairs fit the shape lists. -/
def Fits (g : Grid) (st : St) (f : Pos → Char) : Prop := ∀ p ∈ cells g, f p ∈ look g st p

theorem ok_valid {g st f p} (hv : Valid g f) (hf : Fits g st f) (hp : p ∈ cells g) : ok g st p (f p) = true := by
  unfold ok; refine List.all_eq_true.2 fun d hd => ?_; have := (hv.1 p hp).2 d hd; split
  · rename_i ho; simp only [ho, true_and] at this
    exact List.any_eq_true.2 ⟨_, hf _ (cell_iff.2 ho), by simp [this]⟩
  · simp_all

theorem fits_step {g f st} (hv : Valid g f) (h : Fits g st f) (p) : Fits g (st.insert p ((look g st p).filter (ok g st p))) f :=
  fun r hr => by
    rw [look_ins]; split
    · subst_vars; exact List.mem_filter.2 ⟨h _ hr, ok_valid hv h hr⟩
    · exact h r hr

/-- The worklist run from the sketch, with the facts both parts need. -/
def root (g : Grid) : {st : St // I g st ∧ Good g st ∧ (∀ f, Valid g f → Fits g st f) ∧ Closed g st} :=
  let ⟨(st, _), hI, ⟨hG, hF⟩, hc⟩ := prop g (fun st => Good g st ∧ ∀ f, Valid g f → Fits g st f)
    (fun st p h => ⟨good_step h.1 p, fun f hv => fits_step hv (h.2 f hv) p⟩) ∅ (cells g) [] (fun p => by simp [look])
    ⟨fun p s hs hn => absurd (allowed_dom0.2 hs) (by simpa [look] using hn),
     fun f hv p hp => by simpa [look] using allowed_dom0.2 (hv.1 p hp).1⟩ (fun p hp hq => absurd hp hq)
  ⟨st, hI, hG, hF, hc⟩

def solve (g : Grid) : {v // Total g v} :=
  let ⟨st, hI, hG, _, cl⟩ := root g
  let f := fun p => match look g st p with | [s] => some s | _ => none
  ⟨value g f, f, fun p _ s => by
    constructor
    · intro h; simp only [f] at h; split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h; subst h
      rename_i e
      exact ⟨allowed_dom0.1 ((hI p).subset (by simp [e])), fun hx => complete hI cl hx (by simp [e]),
        fun t ht hne => hG p t ht (by simp [e, hne])⟩
    · rintro ⟨ha, hx, ho⟩
      have hs : s ∈ look g st p := Classical.byContradiction fun hn => hx (hG p s ha hn)
      simp only [f, single (nodup_look hI p) hs fun x hx' => Classical.byContradiction fun e =>
        complete hI cl (ho x (allowed_dom0.1 ((hI p).subset hx')) e) hx'], rfl⟩

/-! Part 2. A walk along tiles with one shape left finds the loop through them; if it closes before
covering every tile, no repair fits (`no_fit`). -/

def one (g : Grid) (st : St) (p : Pos) : Char := (look g st p).headD ' '
abbrev Single (g : Grid) (st : St) (p : Pos) : Prop := look g st p = [one g st p]

theorem Reach.trans {f p q r} (h : Reach f p q) (h' : Reach f q r) : Reach f p r := by
  induction h with
  | refl => exact h'
  | step hd _ ih => exact .step hd (ih h')

theorem Reach.tail {f p q d} (h : Reach f p q) (hd : d ∈ arms (f q)) : Reach f p (mv q d) :=
  h.trans (.step hd (.refl _))

/-- What the walk has seen (`V`) and still has to visit (`stk`). -/
def CInv (g : Grid) (st : St) (p0 : Pos) (stk V : List Pos) : Prop :=
  (∀ x ∈ V ++ stk, x ∈ cells g ∧ Reach (one g st) p0 x) ∧ p0 ∈ V ++ stk ∧ V.Nodup ∧
  ∀ x ∈ V, Single g st x ∧ ∀ d ∈ arms (one g st x), mv x d ∈ V ++ stk

theorem len_filter_lt {l V : List Pos} {x} (hx : x ∈ l) (hV : x ∉ V) :
    (l.filter (· ∉ x :: V)).length < (l.filter (· ∉ V)).length := by
  have : l.filter (· ∉ x :: V) = (l.filter (· ∉ V)).filter (· ≠ x) := by
    rw [List.filter_filter]; exact List.filter_congr fun y _ => by simp
  rw [this]; exact List.length_filter_lt_length_iff_exists.2 ⟨x, by simp [hx, hV], by simp⟩

/-- Depth-first walk from `p0` along tiles with one shape left; stops at a tile with more. -/
def comp (g : Grid) (st : St) (hc : Closed g st) (p0 : Pos) (stk : List Pos) (S : Std.HashSet Pos) (V : List Pos)
    (hS : ∀ x, x ∈ S ↔ x ∈ V) (h : CInv g st p0 stk V) :
    PSum {V // CInv g st p0 [] V} {x // x ∈ cells g ∧ ¬ Single g st x} :=
  match stk with
  | [] => .inl ⟨V, h⟩
  | x :: stk =>
    if hx : S.contains x then comp g st hc p0 stk S V hS (by
      have hx := (hS x).1 (Std.HashSet.contains_iff_mem.1 hx)
      have e : ∀ y, y ∈ V ++ x :: stk ↔ y ∈ V ++ stk := fun y => by
        simp only [List.mem_append, List.mem_cons]; constructor
        · rintro (h | rfl | h)
          · exact .inl h
          · exact .inl hx
          · exact .inr h
        · rintro (h | h)
          · exact .inl h
          · exact .inr (.inr h)
      obtain ⟨h1, h2, h3, h4⟩ := h
      exact ⟨fun y hy => h1 y ((e y).2 hy), (e _).1 h2, h3, fun y hy => ⟨(h4 y hy).1, fun d hd => (e _).1 ((h4 y hy).2 d hd)⟩⟩)
    else if hs : Single g st x then
      comp g st hc p0 ((arms (one g st x)).map (mv x) ++ stk) (S.insert x) (x :: V)
        (fun y => by rw [Std.HashSet.mem_insert, hS, List.mem_cons, beq_iff_eq]; exact or_congr_left ⟨Eq.symm, Eq.symm⟩)
        (by
          obtain ⟨h1, h2, h3, h4⟩ := h
          have hxV : x ∉ V := fun m => hx (Std.HashSet.contains_iff_mem.2 ((hS x).2 m))
          have ⟨hxc, hxr⟩ := h1 x (by simp)
          refine ⟨fun y hy => ?_, by simp at h2 ⊢; grind, List.nodup_cons.2 ⟨hxV, h3⟩, fun y hy => ?_⟩
          · simp only [List.mem_append, List.mem_cons, List.mem_map] at hy
            rcases hy with (rfl | hy) | ⟨d, hd, rfl⟩ | hy
            · exact ⟨hxc, hxr⟩
            · exact h1 y (by simp [hy])
            · refine ⟨?_, hxr.tail hd⟩
              have := List.all_eq_true.1 (hc x hxc (one g st x) (by rw [hs]; simp)) d (arms_dirs hd)
              rw [cell_iff]; split at this
              · assumption
              · simp [hd] at this
            · exact h1 y (by simp [hy])
          · rcases List.mem_cons.1 hy with rfl | hy
            · exact ⟨hs, fun d hd => by simp; grind⟩
            · refine ⟨(h4 y hy).1, fun d hd => ?_⟩; have := (h4 y hy).2 d hd; simp at this ⊢; grind)
    else .inr ⟨x, (h.1 x (by simp)).1, hs⟩
termination_by (((cells g).filter (· ∉ V)).length, stk.length)
decreasing_by
  · exact Prod.Lex.right _ (by simp)
  · have hxV : x ∉ V := fun m => hx (Std.HashSet.contains_iff_mem.2 ((hS x).2 m))
    exact Prod.Lex.left _ _ (len_filter_lt (h.1 x (by simp)).1 hxV)

/-- A closed walk that misses a tile: no repair fits. -/
theorem no_fit {g st p0 V f} (h : CInv g st p0 [] V) (hlt : V.length < (cells g).length) (hv : Valid g f)
    (hf : Fits g st f) : False := by
  obtain ⟨h1, h2, -, h4⟩ := h; simp only [List.append_nil] at h1 h2 h4
  have hfx : ∀ x ∈ V, f x = one g st x := fun x hx => by
    have := hf x (h1 x hx).1; rw [(h4 x hx).1] at this; simpa using this
  have : ∀ x y, Reach f x y → x ∈ V → y ∈ V := fun x y hr => by
    induction hr with
    | refl => exact id
    | step hd _ ih => intro hx; rw [hfx _ hx] at hd; exact ih ((h4 _ hx).2 _ hd)
  have hsub : cells g ⊆ V := fun y hy => this _ _ (hv.2 p0 (h1 p0 h2).1 y hy) h2
  have h5 : (cells g).length ≤ V.length := (Grid.nodup_cells g _).length_le_of_subset hsub; omega

/-- Walk from each changed tile with one shape left; a walk that closes early shows no repair fits. -/
def prune (g : Grid) (st : St) (hI : I g st) (hc : Closed g st) (n : Nat) (hn : n = (cells g).length) :
    List Pos → Std.HashSet Pos → Option (PLift (∀ f, Valid g f → ¬ Fits g st f))
  | [], _ => none
  | x :: xs, seen =>
    if seen.contains x then prune g st hI hc n hn xs seen
    else if hs : Single g st x then
      have hx : x ∈ cells g := cell_of_look hI (s := one g st x) (by rw [hs]; simp)
      match comp g st hc x [x] ∅ [] (by simp [Std.HashSet.not_mem_empty])
          ⟨by simp [hx]; exact .refl _, by simp, List.nodup_nil, by simp⟩ with
      | .inl ⟨V, hV⟩ => if hlt : V.length < n then some ⟨fun f hv hf => no_fit hV (hn ▸ hlt) hv hf⟩
        else prune g st hI hc n hn xs (V.foldl (·.insert ·) seen)
      | .inr _ => prune g st hI hc n hn xs seen
    else prune g st hI hc n hn xs seen

/-- A tile with the fewest shapes left, among those with at least two. -/
def pick (g : Grid) (st : St) : List Pos → Option Pos
  | [] => none
  | p :: ps => let r := pick g st ps
    if (look g st p).length < 2 then r else match r with
    | some q => if (look g st q).length < (look g st p).length then some q else some p
    | none => some p

theorem pick_spec (g st) : ∀ l, (∀ p, pick g st l = some p → p ∈ l ∧ 2 ≤ (look g st p).length) ∧
    (pick g st l = none → ∀ p ∈ l, (look g st p).length < 2)
  | [] => by simp [pick]
  | p :: ps => by
    have ih := pick_spec g st ps; simp only [pick]
    split
    · exact ⟨fun q h => ⟨List.mem_cons_of_mem _ (ih.1 q h).1, (ih.1 q h).2⟩, fun h q hq => by
        rcases List.mem_cons.1 hq with rfl | hq; · assumption
        exact ih.2 h q hq⟩
    · split
      · rename_i q hq; split
        · exact ⟨fun r h => by cases h; exact ⟨List.mem_cons_of_mem _ (ih.1 q hq).1, (ih.1 q hq).2⟩, by simp⟩
        · exact ⟨fun r h => by cases h; exact ⟨by simp, by omega⟩, by simp⟩
      · exact ⟨fun r h => by cases h; exact ⟨by simp, by omega⟩, by simp⟩

theorem agree_value {g f f'} (h : ∀ p ∈ cells g, f p = f' p) : value g (some ∘ f) = value g (some ∘ f') :=
  congrArg List.sum (List.map_congr_left fun p hp => by simp [h p hp])

/-- Every valid repair that fits the shape lists agrees on the board with one in the returned list,
and every one returned is valid. Branches on a tile with the fewest shapes left. -/
def search (g : Grid) (C : List Pos) (hC : C = cells g) (st : St) (hI : I g st) (hc : Closed g st) (ch : List Pos) :
    {L : List (Pos → Char) // (∀ f ∈ L, Valid g f) ∧ ∀ f, Valid g f → Fits g st f → ∃ f' ∈ L, ∀ p ∈ cells g, f p = f' p} :=
  match prune g st hI hc C.length (hC ▸ rfl) ch ∅ with
  | some ⟨h⟩ => ⟨[], by simp, fun f hv hf => absurd hf (h f hv)⟩
  | none =>
  match hp : pick g st C with
  | some p =>
    have ⟨hpC, h2⟩ := (pick_spec g st C).1 p hp
    have hpc : p ∈ cells g := hC ▸ hpC
    let child (s : {s // s ∈ look g st p}) : {L : List (Pos → Char) // (∀ f ∈ L, Valid g f) ∧
        ∀ f, Valid g f → Fits g (st.insert p [s.1]) f → ∃ f' ∈ L, ∀ q ∈ cells g, f q = f' q} :=
      match prop g (fun t => size g t ≤ size g (st.insert p [s.1]) ∧ ∀ f, Valid g f → Fits g (st.insert p [s.1]) f → Fits g t f)
        (fun t r h => ⟨Nat.le_trans (size_le (List.length_filter_le _ _)) h.1, fun f hv hf => fits_step hv (h.2 f hv hf) r⟩)
        (st.insert p [s.1]) (dirs.map (mv p)) [p]
        (fun r => by
          rw [look_ins]; split
          · subst_vars; exact (List.singleton_sublist.2 s.2).trans (hI _)
          · exact hI r)
        ⟨Nat.le_refl _, fun _ _ h => h⟩
        (fun r hr hq t ht => by
          rw [ok_ins hq]; rw [look_ins] at ht; split at ht
          · subst_vars; simp at ht; subst ht; exact hc _ hpc _ s.2
          · exact hc r hr t ht) with
      | ⟨(st', ch'), hI', hP, hc'⟩ =>
        have : size g st' < size g st := Nat.lt_of_le_of_lt hP.1 (size_lt (hC ▸ hpC) (by simp; omega))
        let ⟨L, h1, h2⟩ := search g C hC st' hI' hc' ch'
        ⟨L, h1, fun f hv hf => h2 f hv (hP.2 f hv hf)⟩
    ⟨(look g st p).attach.flatMap fun s => (child s).1, fun f hf => by
      obtain ⟨s, -, hs⟩ := List.mem_flatMap.1 hf; exact (child s).2.1 f hs, fun f hv hf => by
      obtain ⟨f', hf', e⟩ := (child ⟨f p, hf p (hC ▸ hpC)⟩).2.2 f hv fun r hr => by
        rw [look_ins]; split
        · subst_vars; simp
        · exact hf r hr
      exact ⟨f', List.mem_flatMap.2 ⟨_, List.mem_attach _ _, hf'⟩, e⟩⟩
  | none =>
    have h1 := (pick_spec g st C).2 hp
    if he : C.any fun q => (look g st q).isEmpty then ⟨[], by simp, fun f hv hf => by
      obtain ⟨q, hq, e⟩ := List.any_eq_true.1 he; have := hf q (hC ▸ hq); simp_all⟩
    else
      have hsing : ∀ q ∈ cells g, Single g st q := fun q hq => by
        have h2 := h1 q (hC ▸ hq); have h3 : ¬ (look g st q).isEmpty := fun e => he (List.any_eq_true.2 ⟨q, hC ▸ hq, e⟩)
        show look g st q = [(look g st q).headD ' ']
        generalize look g st q = l at *; rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> simp_all <;> omega
      have loc : ∀ p ∈ cells g, ∀ d ∈ dirs, (d ∈ arms (one g st p) ↔ isOpen g (mv p d) = true ∧ neg d ∈ arms (one g st (mv p d))) :=
        fun p hp d hd => by
          have := List.all_eq_true.1 (hc p hp (one g st p) (by rw [hsing p hp]; simp)) d hd; split at this
          · rename_i ho; obtain ⟨t, ht, ha⟩ := List.any_eq_true.1 this
            rw [hsing _ (cell_iff.2 ho)] at ht; simp at ht; subst ht; simp at ha; simp [ho, ha]
          · simp_all
      match h0 : C with
      | [] => ⟨[one g st], fun f hf => by
          simp at hf; subst hf; exact ⟨fun p hp => by rw [← hC] at hp; simp at hp, fun p hp => by rw [← hC] at hp; simp at hp⟩,
          fun f _ _ => ⟨one g st, by simp, fun p hp => by rw [← hC] at hp; simp at hp⟩⟩
      | p0 :: _ =>
        have hp0 : p0 ∈ cells g := hC ▸ List.mem_cons_self
        match comp g st hc p0 [p0] ∅ [] (by simp [Std.HashSet.not_mem_empty]) ⟨by simp [hp0]; exact .refl _, by simp, List.nodup_nil, by simp⟩ with
        | .inr ⟨x, hx, hn⟩ => absurd (hsing x hx) hn
        | .inl ⟨V, hV⟩ =>
          if hlt : V.length < (cells g).length then ⟨[], by simp, fun f hv hf => (no_fit hV hlt hv hf).elim⟩
          else
            have hall : ∀ x ∈ cells g, x ∈ V := fun x hx => Classical.byContradiction fun hn => by
              have : V ⊆ (cells g).erase x := fun y hy => (List.mem_erase_of_ne (by rintro rfl; exact hn hy)).2 (hV.1 y (by simpa using hy)).1
              have := hV.2.2.1.length_le_of_subset this; rw [List.length_erase_of_mem hx] at this
              have := List.length_pos_of_mem hx; omega
            have back : ∀ x y, x ∈ cells g → Reach (one g st) x y → Reach (one g st) y x := fun x y hx hr => by
              induction hr with
              | refl => exact .refl _
              | @step a b d hd _ ih =>
                have ⟨ho, hb⟩ := (loc a hx d (arms_dirs hd)).1 hd
                exact (ih (cell_iff.2 ho)).trans (.step hb (by rw [(mv_back (arms_dirs hd)).2]; exact .refl _))
            ⟨[one g st], fun f hf => by
              simp at hf; subst hf
              refine ⟨fun p hp => ⟨allowed_dom0.1 ((hI p).subset (by rw [hsing p hp]; simp)), loc p hp⟩, fun p hp q hq => ?_⟩
              have hpV := (hV.1 p (by simpa using hall p hp)).2; have hqV := (hV.1 q (by simpa using hall q hq)).2
              exact (back _ _ hp0 hpV).trans hqV,
             fun f _ hf => ⟨one g st, by simp, fun p hp => by have := hf p hp; rw [hsing p hp] at this; simpa using this⟩⟩
termination_by size g st

/-- The print time of the full repair, with its proof; or a proof that no single answer exists. -/
def solve2 (g : Grid) : PSum {v // Repair g v} (∀ v, ¬ Repair g v) :=
  let ⟨st, hI, _, hF, hc⟩ := root g
  match search g (cells g) rfl st hI hc [] with
  | ⟨[], _, h2⟩ => .inr fun _ ⟨⟨f, hv⟩, _⟩ => by obtain ⟨_, h, _⟩ := h2 f hv (hF f hv); simp at h
  | ⟨f :: L, h1, h2⟩ =>
    if he : (f :: L).all fun f' => value g (some ∘ f') == value g (some ∘ f) then
      .inl ⟨value g (some ∘ f), ⟨f, h1 f (by simp)⟩, fun f'' hv => by
        obtain ⟨f', hf', e⟩ := h2 f'' hv (hF f'' hv)
        rw [agree_value e]; simpa using List.all_eq_true.1 he f' hf'⟩
    else .inr fun v ⟨_, hv⟩ => he (List.all_eq_true.2 fun f' hf' => by
      simp [hv f' (h1 f' hf'), hv f (h1 f (by simp))])

def answer2 (g : Grid) : String := match solve2 g with | .inl ⟨v, _⟩ => toString v | .inr _ => "none"

def ex1 := "...#..\n......\nF...F.\nL..7..\n......\n...#.."
def ex3 := "..........\n.|.F..|...\n..|....-..\n...L.F-..J\nL...#...-.\n.....-...|\n..7#L..|..\n|.........\n..||..-.-.\n.........."
#guard (solve (.parse ex1)).1 == 290521
#guard (solve (.parse "...\n.#.\n...")).1 == 50104
#guard (solve (.parse ex3)).1 == 1853455
#guard answer2 (.parse ex1) == "662985"
#guard answer2 (.parse ex3) == "2663193"

def main : IO Unit := do
  let g := Grid.parse (← IO.FS.readFile "day9/9.txt")
  IO.println s!"{(solve g).1} {answer2 g}"
