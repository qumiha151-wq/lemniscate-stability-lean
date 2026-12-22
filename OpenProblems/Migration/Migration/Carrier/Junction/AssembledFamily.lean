import Migration.Carrier.Junction.ImmersedTriples

/-! # An immersed trajectory with five jointly continuous spatial derivatives across both junctions -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Junction

section
open Wiener Evolution Frequency LongPeriod CellFourier Reconstruction Damped Terminal
open Modulation Release Orbit Macroscopic
variable {a b A B S C E F G J K L M r t x κ : ℝ} {N : ℤ} {j i : ℕ}
  {X Y Z H : ℝ → ℝ → ℂ} {γ : ℝ → ℂ} {f g : Wiener.Field a b}

/-- A time-dependent immersion with continuous spatial derivatives up to
order five. No choice of tangential velocity is part of this definition. -/
structure Immersion (a b : ℝ) (X : ℝ → ℝ → ℂ) : Prop where
  spatial : SmoothInSpace a b 5 X
  closed : ∀ t ∈ Icc a b, Function.Periodic (X t) (2*π)
  speed : ∀ t ∈ Icc a b, ∀ x, deriv (X t) x ≠ 0

theorem Segment.immersion (d : Segment a b κ X) : Immersion a b X :=
  ⟨d.spatial,d.closed,d.speed⟩

theorem on_product {E : Type*} [TopologicalSpace E] {f : ℝ → ℝ → E} :
    Continuous (fun p : Cylinder a b => f p.1 p.2) ↔
      ContinuousOn (Function.uncurry f) (Icc a b ×ˢ univ) := by
  constructor
  · intro h
    rw [continuousOn_iff_continuous_domRestrict]
    have v : Continuous (fun p : ↥(Icc a b ×ˢ (univ : Set ℝ)) =>
        ((⟨p.val.1,p.property.1⟩ : Icc a b),p.val.2)) :=
      (continuous_subtype_val.fst.subtype_mk _).prodMk continuous_subtype_val.snd
    exact h.comp v
  intro h
  have v : Continuous (fun p : Cylinder a b => ((p.1:ℝ),p.2)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  exact h.comp_continuous v (fun p => ⟨p.1.property,mem_univ _⟩)

def row (X : ℝ → ℝ → ℂ) (i : ℕ) (t : ℝ) := iteratedDeriv i (X t)

theorem Immersion.joint (d : Immersion a b X) (h : i ≤ 5) :
    ContinuousOn (Function.uncurry (row X i)) (Icc a b ×ˢ univ) :=
  (on_product (f:=row X i)).mp (d.spatial.joint i h)

theorem Immersion.congr (d : Immersion a b X) (e : EqOn Y X (Icc a b)) :
    Immersion a b Y := by
  have h : Release.read (a:=a) (b:=b) Y = Release.read X :=
    funext fun y => congrFun (e y.1.property) _
  refine ⟨?_,fun _ q => by rw [e q]; exact d.closed _ q,
    fun _ q => by rw [e q]; exact d.speed _ q⟩
  unfold SmoothInSpace
  rw [h]
  exact d.spatial

theorem Immersion.join (h : a ≤ t) (k : t ≤ b) (d : Immersion a t X) (e : Immersion t b X) :
    Immersion a b X := by
  have l := Icc_union_Icc_eq_Icc h k
  have u (s) (w : s ∈ Icc a b) : s ∈ Icc a t ∨ s ∈ Icc t b := by
    rw [← l] at w
    exact w
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro τ
    rcases u _ τ.property with w|w
    · exact d.spatial.space ⟨_,w⟩
    exact e.spatial.space ⟨_,w⟩
  · intro i m
    have c := (d.joint m).union_of_isClosed (e.joint m)
      (isClosed_Icc.prod isClosed_univ) (isClosed_Icc.prod isClosed_univ)
    rw [← union_prod,l] at c
    exact (on_product (f:=row X i)).mpr c
  · exact fun s w => (u _ w).elim (d.closed s) (e.closed s)
  exact fun s w => (u _ w).elim (d.speed s) (e.speed s)

end

/-! ## One parameterized curve on one time interval with two identified junctions -/

section
open Wiener Evolution Frequency LongPeriod CellFourier Reconstruction Damped Terminal
open Modulation Release Orbit Macroscopic
variable {a b A B S C E F G J K L M r t x κ : ℝ} {N : ℤ} {j i : ℕ}
  {X Y Z H : ℝ → ℝ → ℂ} {γ : ℝ → ℂ} {f g : Wiener.Field a b}

theorem Segment.shift (d : Segment a b κ X)
    (f : ∀ s ∈ Icc A B, s-t ∈ Icc a b)
    (g : ∀ s ∈ Ioo A B, s-t ∈ Ioo a b)
    (e : ∀ s ∈ Icc A B, Y s = X (s-t)) : Segment A B κ Y := by
  let ι (s : Icc A B) : Icc a b := ⟨s-t,f s s.property⟩
  have c : Continuous (fun p : Cylinder A B => (ι p.1,p.2)) :=
    (((continuous_subtype_val.comp continuous_fst).sub continuous_const).subtype_mk _).prodMk
      continuous_snd
  have w (s) (h : s ∈ Ioo A B) (x : ℝ) :
      (fun z => Y z x) =ᶠ[𝓝 s] fun z => X (z-t) x := by
    filter_upwards [Ioo_mem_nhds h.1 h.2] with r k
    rw [e _ (Ioo_subset_Icc_self k)]
  obtain ⟨v,p,k⟩ := d.velocity
  refine ⟨⟨?_,⟨_,p.comp c,fun s h x =>
    ((k (ι s) (g _ h) x).comp_sub_const (s:ℝ) t).congr_of_eventuallyEq (w _ h x)⟩⟩,
    fun s h => by rw [e s h]; exact d.closed _ (f s h),
    fun s h => by rw [e s h]; exact d.speed _ (f s h),?_⟩
  · have l : Release.read (a:=A) (b:=B) Y = fun q : Cylinder A B => X (ι q.1) q.2 :=
      funext fun q => congrFun (e _ q.1.property) _
    unfold SmoothInSpace
    rw [l]
    exact ⟨fun s => d.spatial.space (ι s),fun i h => (d.spatial.joint i h).comp c⟩
  intro s h x
  let τ : Icc A B := ⟨_,Ioo_subset_Icc_self h⟩
  have u := k (ι τ) (g _ h) x
  have y := ((u.comp_sub_const s t).congr_of_eventuallyEq (w _ h x)).deriv
  rw [normalDefect,y,← u.deriv,e _ (Ioo_subset_Icc_self h)]
  exact d.law _ (g _ h) x

theorem Segment.congr (d : Segment a b κ X) (e : EqOn Y X (Icc a b)) :
    Segment a b κ Y :=
  d.shift (t:=0) (fun _ h => by simpa) (fun _ h => by simpa)
    (fun _ h => by simpa using e h)

def assemble (b : ℝ) (H U V : ℝ → ℝ → ℂ) (s : ℝ) :=
  if s ≤ 0 then H s else if s ≤ b then U s else V (s-b)

structure Across (a b c κ : ℝ) (X : ℝ → ℝ → ℂ) : Prop where
  before : a < 0
  after : 0 < b
  later : b < c
  early : Segment a 0 0 X
  middle : Segment 0 b κ X
  late : Segment b c κ X

theorem Across.immersion (d : Across a b S κ X) : Immersion a S X :=
  Immersion.join d.before.le (d.after.trans d.later).le d.early.immersion
    (Immersion.join d.after.le d.later.le d.middle.immersion d.late.immersion)

theorem Triple.assemble {U V : ℝ → ℝ → ℂ} (d : Triple a b S κ H U V)
    (c : a < 0) (h : 0 < b) (u : 0 < S) :
    let X := Junction.assemble b H U V
    Across a b (b+S) κ X ∧ X a = H a ∧ X (b+S) = V S := by
  intro X
  have p : b < b+S := lt_add_of_pos_right _ u
  have q : ∀ s ∈ Icc b (b+S), X s = V (s-b) := by
    intro s w
    rcases w.1.eq_or_lt with r|r
    · subst s
      simp [X,Junction.assemble,h.not_ge,d.at_switch]
    simp [X,Junction.assemble,r.not_ge,(h.trans r).not_ge]
  refine ⟨⟨c,h,p,d.first.congr ?_,d.middle.congr ?_,d.last.shift (t:=b) ?_ ?_ q⟩,
    by simp [X,Junction.assemble,c.le],by rw [q _ (right_mem_Icc.mpr p.le),add_sub_cancel_left]⟩
  · intro s w
    simp [X,Junction.assemble,w.2]
  · intro s w
    rcases w.1.eq_or_lt with r|r
    · subst s
      simp [X,Junction.assemble,d.at_zero]
    simp [X,Junction.assemble,r.not_ge,w.2]
  · intro s w
    exact ⟨sub_nonneg.mpr w.1,by linarith [w.2]⟩
  intro s w
  exact ⟨sub_pos.mpr w.1,by linarith [w.2]⟩

end

/-! ## One immersed trajectory for each outcome in a common window -/

section
open Wiener Evolution Frequency LongPeriod CellFourier Reconstruction Damped Terminal
open Modulation Release Orbit Macroscopic
variable {a b A B S C E F G J K L M r t x κ : ℝ} {N : ℤ} {j i : ℕ}
  {X Y Z H : ℝ → ℝ → ℂ} {γ : ℝ → ℂ} {f g : Wiener.Field a b}

open Comparison Corrector Departure
variable {P X₀ U : Comparison.Sequence} {ε α δ η μ : ℝ} {D : Branch}
  {W : Background Y A 0} {ν : ℂ} {n : ℕ}

def Event (ν : ℂ) (B S l δ η : ℝ) (γ : ℝ → ℂ) : Prop :=
  ∃ a b H, a < 0 ∧ 0 < b ∧ ∀ κ : ℝ, |κ| ≤ η →
    ∃ X, X a = γ ∧ EqOn X H (Icc a 0) ∧ Across a b (b+S) κ X ∧
      Immersion a (b+S) X ∧ Gap.Window ν l B δ (X a) (X (b+S)) ∧
      B < Gap.gap ν (X a) (X (b+S)) / Repeat.length (X a)

theorem Outcome.event {l : ℝ} (d : Outcome ν B S l δ η γ) (s : 0 < S) :
    Event ν B S l δ η γ := by
  obtain ⟨a,b,H,c,p,j,m⟩ := d
  refine ⟨a,b,H,c,p,?_⟩
  intro κ k
  obtain ⟨U,V,q,y⟩ := m κ k
  obtain ⟨w,g,h⟩ := q.assemble c p s
  refine ⟨_,g.trans j,?_,w,w.immersion,by rw [g,j,h]; exact y⟩
  intro t l
  simp [assemble,l.2]

/-- All times, the initial curve and the separating line are shared.
The common history is free. On the last two open intervals the coefficient
is κ. For κ = 0 the same normal law holds off the two junctions. -/
theorem assembled_family (D : Branch) (l : 0 < ε) (c : A < 0)
    (h : RegularOn Y (Icc (A-ε) (0+ε))) (y : Modulation.Cyclic Y)
    (m : Follows Y (Icc A 0)) (q : PhaseSimple Y A 0)
    (s : 0 < S) (b : Benchmark S X) (e : X 0 = Y 0)
    (a : α ∈ Ioo A 0) (p : ‖ν‖ = 1)
    (g : B*(Repeat.length (Y α)/drift) < Gap.gap ν (Y α) (X S))
    (o : ∃ᶠ d in 𝓝[>] (0:ℝ), Releases (Y 0) D d) :
    ∃ (P : Comparison.Sequence) (l δ η μ : ℝ),
      0 < δ ∧ 0 < η ∧ 0 < μ ∧ SimplePhase (positivePart P) A 0 μ ∧
      (∀ᶠ n : ℕ in atTop, Event ν B S l δ η (initialCurve P α n)) ∧
      Tendsto (fun n => Repeat.length (initialCurve P α n)) atTop
        (𝓝 (Repeat.length (Y α)/drift)) := by
  obtain ⟨W⟩ := prepare l c h y m
  obtain ⟨F,G,μ,_,_,u,v⟩ := traced_projection D W 9 q
  obtain ⟨d,k,r⟩ := (o.and_eventually v).exists
  obtain ⟨_,X₀,P,U,z,i,w⟩ := r
  obtain ⟨Z,b₀,b₁,b₂⟩ := k
  have y₀ := q α (Ioo_subset_Icc_self a)
  obtain ⟨l,δ,η,f,j,t₀⟩ := regular_outcomes z i b₀ b₁ b₂ s b e a y₀ p g
  refine ⟨P,l,δ,η,μ,f,j,u,w,t₀.mono fun _ j => j.event s,?_⟩
  simpa only [initialCurve_eq] using (z.original.paired.start_slice a y₀).2.1

end

end Junction

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Junction.Immersion.join
#print axioms MigrationGeometry.Carrier.Junction.Triple.assemble
#print axioms MigrationGeometry.Carrier.Junction.Across.immersion
#print axioms MigrationGeometry.Carrier.Junction.assembled_family
