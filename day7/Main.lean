/-! Day 7: locations given by coordinates, offsets and midpoints. Part 1: where is `SHOVEL`?
Part 2: where is `X`? Spec: `parse`, `Sat`, `Located`, and the type of `solve`. -/

attribute [local simp] Rat.zero_add Rat.add_zero Rat.mul_one Rat.one_mul Rat.zero_mul Rat.mul_zero Rat.sub_self

inductive Rule | fix (p : Int × Int) | off (d : Int × Int) (m : String) | mid (a b : String)

def pt (s : String) : Option (Int × Int) :=
  match s.splitOn "," with
  | [x, y] => do some (← (x.replace "+" "").toInt?, ← (y.replace "+" "").toInt?)
  | _ => none

/-- Each line: a name and the rule that places it. -/
def parse (s : String) : List (String × Rule) := (s.splitOn "\n").filterMap fun l =>
  match l.splitOn " " with
  | [n, "is", "at", p] => (pt p).map fun p => (n, .fix p)
  | [n, "is", d, "from", m] => (pt d).map fun d => (n, .off d m)
  | [n, "is", "between", a, "and", b] => some (n, .mid a b)
  | _ => none

/-- `f` places every location so that every instruction holds ("exactly halfway" may be a half point). -/
def Sat (I : List (String × Rule)) (f : String → Rat × Rat) : Prop := ∀ e ∈ I, match e.2 with
  | .fix p => f e.1 = ((p.1 : Rat), (p.2 : Rat))
  | .off d m => f e.1 = ((f m).1 + d.1, (f m).2 + d.2)
  | .mid a b => f e.1 = (((f a).1 + (f b).1) / 2, ((f a).2 + (f b).2) / 2)

/-- The instructions put `t` at `a`: they can all hold, and whenever they all hold, `t` is at `a`. -/
def Located (I : List (String × Rule)) (t : String) (a : Rat × Rat) : Prop :=
  (∃ f, Sat I f) ∧ ∀ f, Sat I f → f t = a

/-! Linear equations `Σ c·g(n) = k`, one coordinate at a time. -/

abbrev Lin := List (String × Rat)

def scale (k : Rat) (e : Lin) : Lin := e.map fun p => (p.1, k * p.2)

def ev (e : Lin) (g : String → Rat) : Rat := (e.map fun p => p.2 * g p.1).sum

/-- The total coefficient of `v` in `e`. -/
def coef (e : Lin) (v : String) : Rat := ev e fun n => if n = v then 1 else 0

def Holds (g : String → Rat) (r : Lin × Rat) : Prop := ev r.1 g = r.2
def AllHold (S : List (Lin × Rat)) (g : String → Rat) : Prop := ∀ r ∈ S, Holds g r

theorem ev_scale (k e g) : ev (scale k e) g = k * ev e g := by induction e <;> simp_all [ev, scale]; grind

theorem ev_update (e g v x) : ev e (fun n => if n = v then x else g n) = ev e g + coef e v * (x - g v) := by
  induction e <;> simp_all [ev, coef] <;> split <;> grind

theorem ev_append (a b : Lin) (g) : ev (a ++ b) g = ev a g + ev b g := by simp [ev, List.sum_append]

theorem ev_zero (e : Lin) : ev e (fun _ => 0) = 0 := by induction e <;> simp_all [ev]

theorem ev_split (e v g) : ev e g = coef e v * g v + ev (e.filter fun q => q.1 ≠ v) g := by
  induction e <;> simp_all [ev, coef, List.filter_cons] <;> split <;> simp_all <;> grind

theorem coef_filter {e : Lin} {v u} (h : u ≠ v) : coef (e.filter fun q => q.1 ≠ v) u = coef e u := by
  rw [coef, coef, ev_split e v]; simp [Ne.symm h]

/-- `ev e` only sees the names whose total coefficient is not zero. -/
theorem ev_congr : ∀ (e : Lin) g g', (∀ q ∈ e, coef e q.1 = 0 ∨ g q.1 = g' q.1) → ev e g = ev e g'
  | [], _, _, _ => rfl
  | p :: e, g, g', h => by
    rw [ev_split _ p.1 g, ev_split _ p.1 g', ev_congr (_ :: e |>.filter _) g g' fun q hq => ?_]
    · rcases h p (by simp) with h | h <;> simp [h]
    · obtain ⟨hq, hne⟩ := List.mem_filter.1 hq; rw [coef_filter (by simpa using hne)]; exact h q hq
termination_by e => e.length decreasing_by simp; grind

/-- `e` with each name once and no zero coefficients (keeps rows short). -/
def norm : Lin → Lin
  | [] => []
  | p :: e => let r := norm (e.filter fun q => q.1 ≠ p.1)
    if coef (p :: e) p.1 = 0 then r else (p.1, coef (p :: e) p.1) :: r
termination_by e => e.length decreasing_by all_goals simp; grind

theorem ev_norm : ∀ e g, ev (norm e) g = ev e g
  | [], _ => by simp [norm, ev]
  | p :: e, g => by
    have ih := ev_norm (e.filter fun q => q.1 ≠ p.1) g
    rw [norm, ev_split (p :: e) p.1 g]; split <;> simp_all [ev]
termination_by e => e.length decreasing_by simp; grind

/-- Subtract the right multiple of `r1` (whose `v`-coefficient is 1) to clear `v` from `r`. -/
def sub (v : String) (r1 r : Lin × Rat) : Lin × Rat :=
  if coef r.1 v = 0 then r else (norm (r.1 ++ scale (-coef r.1 v) r1.1), r.2 - coef r.1 v * r1.2)

theorem ev_sub (v r1 r g) : ev (sub v r1 r).1 g = ev r.1 g - coef r.1 v * ev r1.1 g ∧
    (sub v r1 r).2 = r.2 - coef r.1 v * r1.2 := by
  unfold sub; split <;> simp_all [ev_norm, ev_append, ev_scale] <;> grind

theorem coef_sub (v r1 r u) : coef (sub v r1 r).1 u = coef r.1 u - coef r.1 v * coef r1.1 u := (ev_sub ..).1

theorem holds_sub {g v r1 r} (h1 : Holds g r1) : Holds g (sub v r1 r) ↔ Holds g r := by
  have := ev_sub v r1 r g; simp only [Holds] at *; rw [this.1, this.2, h1]; grind

/-! Gauss–Jordan elimination. A definition `(v, r)` has coefficient 1 at its own `v` and 0 at
every other definition's. -/

abbrev Def := String × (Lin × Rat)

def Good (D : List Def) : Prop :=
  (D.map (·.1)).Nodup ∧ ∀ d ∈ D, ∀ d' ∈ D, coef d.2.1 d'.1 = if d'.1 = d.1 then 1 else 0

def DefsHold (D : List Def) (g : String → Rat) : Prop := ∀ d ∈ D, Holds g d.2

def elim : List (Lin × Rat) → List Def → Option (List Def)
  | [], D => some D
  | (e, c) :: S, D => match (e.map (·.1)).find? (coef e · ≠ 0) with
    | none => if c = 0 then elim S D else none
    | some v => let r1 := (norm (scale (coef e v)⁻¹ e), c / coef e v)
      elim (S.map (sub v r1)) ((v, r1) :: D.map fun d => (d.1, sub v r1 d.2))
termination_by S => S.length

theorem elim_spec : ∀ S D, Good D → (∀ r ∈ S, ∀ d ∈ D, coef r.1 d.1 = 0) → (∀ D', elim S D = some D' → Good D') ∧
    ∀ g, (AllHold S g ∧ DefsHold D g ↔ ∃ D', elim S D = some D' ∧ DefsHold D' g)
  | [], D, hG, _ => by simp_all [elim, AllHold]
  | (e, c) :: S, D, hG, hC => by
    rw [elim]; split
    · rename_i hf; have h0 : ∀ g, ev e g = 0 := fun g => (ev_congr e g _ fun q hq => .inl (by simp at hf; grind)).trans (ev_zero e)
      have ih := elim_spec S D hG fun r hr => hC r (by simp [hr])
      split
      · refine ⟨ih.1, fun g => ?_⟩; rw [← ih.2]; simp [AllHold, Holds, *]
      · simp [AllHold, Holds, h0]; grind
    · rename_i v hf; have hv : coef e v ≠ 0 := by simpa using List.find?_some hf
      generalize hr1 : (norm (scale (coef e v)⁻¹ e), c / coef e v) = r1
      have ev1 : ∀ g, ev r1.1 g = (coef e v)⁻¹ * ev e g := fun g => by rw [← hr1]; simp [ev_norm, ev_scale]
      have c1v : coef r1.1 v = 1 := by rw [coef, ev1, ← coef]; grind
      have c1D : ∀ d ∈ D, coef r1.1 d.1 = 0 := fun d hd => by rw [coef, ev1, ← coef, hC (e, c) (by simp) d hd]; simp
      have hold1 : ∀ g, Holds g (e, c) ↔ Holds g r1 := fun g => by
        simp only [Holds, ← hr1, ev_norm, ev_scale]; constructor <;> intro h <;> grind
      have ih := elim_spec (S.map (sub v r1)) ((v, r1) :: D.map fun d => (d.1, sub v r1 d.2)) ⟨?_, ?_⟩ ?_
      · refine ⟨ih.1, fun g => ?_⟩; rw [← ih.2]
        simp only [AllHold, DefsHold, List.forall_mem_cons, List.forall_mem_map, hold1]
        by_cases h1 : Holds g r1 <;> simp [holds_sub, h1]
      · simp [Function.comp_def, hG.1]; grind
      · simp only [List.mem_cons, List.mem_map]
        rintro d (rfl | ⟨d, hd, rfl⟩) d' (rfl | ⟨d', hd', rfl⟩) <;> simp only [coef_sub, c1v] <;> have := hG.2 <;> grind
      · simp only [List.mem_map, List.mem_cons]
        rintro _ ⟨r, hr, rfl⟩ d (rfl | ⟨d, hd, rfl⟩) <;> simp only [coef_sub, c1v] <;> grind
termination_by S => S.length

/-- A solution: set the free names from `b`, then each defined name so its definition holds. -/
def build : List Def → (String → Rat) → String → Rat
  | [], b => b
  | d :: D, b => let g := build D b; fun n => if n = d.1 then d.2.2 - ev d.2.1 g + g d.1 else g n

theorem build_spec (b) : ∀ D, Good D → DefsHold D (build D b) ∧ ∀ n ∉ D.map (·.1), build D b n = b n
  | [], _ => ⟨by simp [DefsHold], fun _ _ => rfl⟩
  | d :: D, hG => by
    obtain ⟨ih, ihf⟩ := build_spec b D ⟨(List.nodup_cons.1 hG.1).2, fun x hx y hy => hG.2 x (by simp [hx]) y (by simp [hy])⟩
    refine ⟨fun d' hd' => ?_, fun n hn => by simp_all [build]⟩
    simp only [build, Holds, ev_update]; have := hG.2 d' hd' d (by simp); have := ih d'; have := hG.1; simp_all [Holds]; grind

/-- In a built solution, a defined name's value comes from the free values alone. -/
theorem build_def {D b} (hG : Good D) {d} (hd : d ∈ D) : build D b d.1 = d.2.2 - ev d.2.1 b + b d.1 := by
  obtain ⟨h, hf⟩ := build_spec b D hG
  have := h d hd; rw [Holds, ev_split _ d.1, ev_congr (List.filter _ _) _ b fun q hq => ?_, hG.2 d hd d hd] at this
  · rw [ev_split d.2.1 d.1 b, hG.2 d hd d hd]; simp at *; grind
  · obtain ⟨hq, hne⟩ := List.mem_filter.1 hq; simp only [decide_eq_true_eq] at hne; rw [coef_filter hne]
    have := hG.2 d hd; by_cases hp : q.1 ∈ D.map (·.1) <;> simp_all <;> grind

/-- `t` has value `c` in every solution, and there is one. -/
def LocS (S : List (Lin × Rat)) (t : String) (c : Rat) : Prop := (∃ g, AllHold S g) ∧ ∀ g, AllHold S g → g t = c

def solveS (S : List (Lin × Rat)) (t : String) : PSum {c // LocS S t c} (∀ c, ¬ LocS S t c) :=
  have spec := elim_spec S [] ⟨List.nodup_nil, by simp⟩ (by simp)
  match h : elim S [] with
  | none => .inr fun _ ⟨⟨g, hg⟩, _⟩ => by simpa [h] using (spec.2 g).1 ⟨hg, by simp [DefsHold]⟩
  | some D =>
    have hG := spec.1 D h
    have sol : ∀ b, AllHold S (build D b) := fun b => by simpa [DefsHold, h] using (spec.2 _).2 ⟨D, h, (build_spec b D hG).1⟩
    match hd : D.find? (·.1 = t) with
    | none => .inr fun c ⟨_, hc⟩ => by
        have := (hc _ (sol fun _ => 0)).trans (hc _ (sol fun n => if n = t then 1 else 0)).symm
        simp [(build_spec _ D hG).2 t (by simp at hd ⊢; grind)] at this
    | some d =>
      have hdD := List.mem_of_find?_eq_some hd
      have hdt : d.1 = t := by simpa using List.find?_some hd
      match hw : (d.2.1.map (·.1)).find? (fun w => w ≠ t && coef d.2.1 w ≠ 0) with
      | none => .inl ⟨d.2.2, ⟨_, sol fun _ => 0⟩, fun g hg => by
          have := (by simpa [DefsHold, h] using (spec.2 g).1 ⟨hg, by simp [DefsHold]⟩ : DefsHold D g) d hdD
          rw [Holds, ev_split _ t, ← hdt, hG.2 d hdD d hdD, ev_congr _ g (fun _ => 0) fun q hq => .inl ?_, ev_zero] at this
          · simpa [hdt] using this
          · obtain ⟨hq, hne⟩ := List.mem_filter.1 hq; simp at hne hw; rw [coef_filter hne]; grind⟩
      | some w => .inr fun c ⟨_, hc⟩ => by
          have := (hc _ (sol fun _ => 0)).trans (hc _ (sol fun n => if n = w then 1 else 0)).symm
          rw [← hdt, build_def hG hdD, build_def hG hdD, ev_zero, hdt] at this
          have := List.find?_some hw; simp [coef] at *; grind

/-! The instructions as equations, x and y separately. -/

def row (i : Bool) (e : String × Rule) : Lin × Rat :=
  let c := fun (p : Int × Int) => ((if i then p.1 else p.2 : Int) : Rat)
  match e.2 with
  | .fix p => ([(e.1, 1)], c p)
  | .off d m => ([(e.1, 1), (m, -1)], c d)
  | .mid a b => ([(e.1, 2), (a, -1), (b, -1)], 0)

theorem sat_iff (I f) : Sat I f ↔ AllHold (I.map (row true)) (fun n => (f n).1) ∧
    AllHold (I.map (row false)) (fun n => (f n).2) := by
  simp only [Sat, AllHold, List.forall_mem_map, ← forall_and]; refine forall_congr' fun ⟨n, r⟩ => imp_congr_right fun _ => ?_
  cases r <;> simp [row, Holds, ev, Prod.ext_iff] <;> grind

theorem loc_iff (I t a) : Located I t a ↔ LocS (I.map (row true)) t a.1 ∧ LocS (I.map (row false)) t a.2 := by
  simp only [Located, LocS, sat_iff]
  exact ⟨fun ⟨⟨f, hx, hy⟩, hu⟩ => ⟨⟨⟨_, hx⟩, fun g hg => congrArg Prod.fst (hu (fun n => (g n, (f n).2)) ⟨hg, hy⟩)⟩,
    ⟨_, hy⟩, fun g hg => congrArg Prod.snd (hu (fun n => ((f n).1, g n)) ⟨hx, hg⟩)⟩, fun ⟨⟨⟨a, ha⟩, ua⟩, ⟨b, hb⟩, ub⟩ =>
    ⟨⟨fun n => (a n, b n), ha, hb⟩, fun f hf => Prod.ext (ua _ hf.1) (ub _ hf.2)⟩⟩

/-- Where `t` is, with the proof; or a proof that the instructions don't pin it to one point. -/
def solve (I : List (String × Rule)) (t : String) : PSum {a // Located I t a} (∀ a, ¬ Located I t a) :=
  match solveS (I.map (row true)) t, solveS (I.map (row false)) t with
  | .inl ⟨x, hx⟩, .inl ⟨y, hy⟩ => .inl ⟨(x, y), (loc_iff I t _).2 ⟨hx, hy⟩⟩
  | .inr h, _ => .inr fun a ha => h a.1 ((loc_iff I t a).1 ha).1
  | _, .inr h => .inr fun a ha => h a.2 ((loc_iff I t a).1 ha).2

def answer (I : List (String × Rule)) (t : String) : String :=
  match solve I t with | .inl ⟨(x, y), _⟩ => s!"{x},{y}" | .inr _ => "nowhere"

def ex := "A is at 10606,13707\nB is +17,-161 from A\nC is -91,+60 from D\nE is at 10379,13888\nG is +0,-0 from H\nSHOVEL is between F and C\nF is at 9960,13817\nD is between E and B"
#guard answer (parse ex) "SHOVEL" == "10185,13797"
#guard answer (parse ex) "G" == "nowhere"

def main : IO Unit := do
  let I := parse (← IO.FS.readFile "day7/7.txt")
  IO.println s!"{answer I "SHOVEL"} {answer I "X"}"
