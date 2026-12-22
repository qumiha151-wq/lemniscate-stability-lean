import Migration.Carrier.Orbit.PhysicalProfile
import Migration.Carrier.HeightSeparation

/-! # Uniform simple arcs for the exact long-period evolution -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Orbit

section

open Modulation Reconstruction
variable {Y X U V : ℝ → ℝ → ℂ} {A B a b t C F δ ε m : ℝ} {N : ℤ}
  (D : Background Y A B)

def PhaseSimple (Y : ℝ → ℝ → ℂ) (A B : ℝ) : Prop :=
  ∀ t ∈ Icc A B, InjOn (Y t) (Ico 0 (2*π))

theorem restrict_continuous
    (c : ∀ t ∈ Icc A B, ∀ a, ContDiffAt ℝ ∞ (Function.uncurry Y) (t,a)) :
    Continuous (Function.uncurry (fun t : Icc A B => Y t)) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨t,x⟩
  have b : ContinuousAt (fun p : Icc A B × ℝ => ((p.1:ℝ),p.2)) (t,x) :=
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).continuousAt
  exact (c _ t.property x).continuousAt.comp (x:=(t,x)) (f:=fun p : Icc A B × ℝ => ((p.1:ℝ),p.2))
    b

include D in
theorem phase_family (s : PhaseSimple Y A B) :
    Chord.Family (fun t : Icc A B => Y t) (fun t : Icc A B => da Y t) π := by
  have c := D.control.base.smooth
  refine Chord.closed_family (restrict_continuous c)
    (restrict_continuous (fun t h x => da_smooth (c t h x))) ?_
    (fun t => D.control.base.regular _ t.property)
    (fun t => D.cycle t) (fun t => s t t.property)
  intro t x
  exact ((smooth_slice (c _ t.property)).differentiable (by decide) x).hasDerivAt

theorem phase_embedded (r : RegularOn Y (Icc A B)) (p : Modulation.Cyclic Y)
    (v : t ∈ Icc A B) (s : InjOn (Y t) (Ico 0 (2*π))) : Gap.Embedded (Y t) :=
  (Gap.embedded_iff (p t) (Fourth.finite (smooth_slice (r.smooth t v)) 1)).mpr
    ⟨r.regular t v,s⟩

end

/-! ## Sharp errors for the chord comparison with an added displacement -/

section

open Modulation Reconstruction
variable {Y X U V : ℝ → ℝ → ℂ} {A B a b t C F δ ε m : ℝ} {N : ℤ}
  (D : Background Y A B)

variable (n : 0 < N) (r : OrbitLaw N a b X) (h : Tracking Y N a b X V U F)

include n r h

theorem Tracking.with_layer (w : t ∈ Ioo a b)
    (p : ∀ x, ‖V t x‖ ≤ C) (q : ∀ x, ‖deriv (V t) x‖ ≤ δ) :
    Chord.Fit (Y (TwoModes.rate N*t)) (da Y (TwoModes.rate N*t)) (X t)
      (N:ℝ) (F+C) (F*(N:ℝ)⁻¹+δ) := by
  refine ⟨by positivity,?_,(r.space _ w).differentiable (by decide),?_,?_⟩
  · rw [show 2*((N:ℝ)*π) = (N:ℝ)*(2*π) by ring]
    exact r.closed _ w
  · intro x
    change ‖X t x - center Y N t x‖ ≤ _
    refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      (add_le_add (h.near t (Ioo_subset_Icc_self w) x) ?_)
    rw [add_sub_cancel_left]
    exact p x
  intro x
  change ‖deriv (X t) x - scaleAt Y N t x * T x‖ ≤ _
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (h.tangent t w x) ?_)
  rw [add_sub_cancel_left]
  exact q x

omit h in
theorem Tracking.fit (u : Tracking Y N a b X 0 U F) (w : t ∈ Ioo a b) :
    Chord.Fit (Y (TwoModes.rate N*t)) (da Y (TwoModes.rate N*t)) (X t)
      (N:ℝ) F (F*(N:ℝ)⁻¹) := by
  simpa only [add_zero] using Tracking.with_layer n r u w
    (C:=0) (δ:=0) (by simp) (by simp)

end

/-! ## Choose the slope radius independently of the period and the length of the slow solve -/

section

open Modulation Reconstruction
variable {Y X U V : ℝ → ℝ → ℂ} {A B a b t C F δ ε m : ℝ} {N : ℤ}
  (D : Background Y A B)

variable (n : 0 < N) (r : OrbitLaw N a b X) (h : Tracking Y N a b X V U F)

structure SimpleAt (X : ℝ → ℂ) (N : ℤ) (m : ℝ) : Prop where
  chord : Chord.Separation X (N:ℝ) m
  speed : ∀ x, m ≤ ‖deriv X x‖
  simple : ∀ x, InjOn X (Ico x (x+(N:ℝ)*(2*π)))

theorem threshold {I : Type} [TopologicalSpace I] [CompactSpace I] [Nonempty I]
    {P Q : I → ℝ → ℂ} (w : Chord.Family P Q π) (s : 0 ≤ F+C) :
    ∃ η m : ℝ, 0 < η ∧ 0 < m ∧ ∀ᶠ N : ℤ in atTop,
      ∀ i X, Chord.Fit (P i) (Q i) X (N:ℝ) (F+C) (F*(N:ℝ)⁻¹+η) → SimpleAt X N m := by
  obtain ⟨d,L,m,g,_,v,t⟩ := w.embedding s
  refine ⟨d/2,m,half_pos g,v,?_⟩
  filter_upwards [tendsto_intCast_atTop_atTop.eventually (eventually_ge_atTop L),
    eventually_small (F/2) (half_pos g)] with M b c
  intro i X w
  have j : F*(M:ℝ)⁻¹+d/2 ≤ d := by linarith
  have e := t _ b i X ⟨w.pos,w.per,w.diff,w.position,fun x => (w.slope x).trans j⟩
  refine ⟨e.1,e.1.speed w.pos w.diff,?_⟩
  rw [show (M:ℝ)*(2*π) = 2*((M:ℝ)*π) by ring]
  exact e.2

include D in
theorem no_crossing (s : PhaseSimple Y A B) (c : 0 ≤ F+C) :
    ∃ η m : ℝ, 0 < η ∧ 0 < m ∧ ∀ᶠ N : ℤ in atTop, 0 < N ∧
      ∀ {a b X U V}, PhaseLinear.Dilation A B a b (TwoModes.rate N) →
        OrbitLaw N a b X → Tracking Y N a b X V U F →
        ∀ t ∈ Ioo a b, (∀ x, ‖V t x‖ ≤ C) → (∀ x, ‖deriv (V t) x‖ ≤ η) → SimpleAt (X t) N m := by
  let : Nonempty (Icc A B) := ⟨A,left_mem_Icc.mpr D.lt.le⟩
  obtain ⟨η,m,p,q,u⟩ := threshold (phase_family D s) c
  refine ⟨η,m,p,q,?_⟩
  filter_upwards [u,eventually_gt_atTop (0:ℤ)] with N e v
  refine ⟨v,?_⟩
  intro a b X U V g r h t w d f
  exact e ⟨_,g.clock.range t (Ioo_subset_Icc_self w)⟩ _ (Tracking.with_layer v r h w d f)

end

/-! ## Simplicity of the nonlinear moving background over the whole phase interval -/

section

open Modulation Reconstruction
variable {Y X U V : ℝ → ℝ → ℂ} {A B a b t C F δ ε m : ℝ} {N : ℤ}
  (D : Background Y A B)

theorem embedded_background {ε : ℝ} (e : 0 < ε) (l : A < B)
    (h : RegularOn Y (Icc (A-ε) (B+ε))) (p : Modulation.Cyclic Y) (f : Follows Y (Icc A B))
    (s : PhaseSimple Y A B) :
    ∃ F m : ℝ, 0 < F ∧ 0 < m ∧ ∀ᶠ N : ℤ in atTop, 0 < N ∧ ∃ X U,
      let a := A / TwoModes.rate N
      let b := B / TwoModes.rate N
      OrbitLaw N a b X ∧ Tracking Y N a b X 0 U F ∧ ∀ t ∈ Ioo a b, SimpleAt (X t) N m := by
  obtain ⟨D⟩ := prepare e l h p f
  obtain ⟨F,w,g⟩ := quantitative_background D 0
  obtain ⟨η,m,z,y,q⟩ := no_crossing D s (add_nonneg w.le le_rfl)
  refine ⟨F,m,w,y,?_⟩
  filter_upwards [g,q] with N u v
  have n := u.1
  have d := PhaseLinear.dilation l.le (show (N:ℝ)⁻¹ ≠ 0 by positivity)
  obtain ⟨X,U,H,k⟩ := u.2 d
  exact ⟨n,X,U,H,k,fun t ht => v.2 d H k t ht (by simp) (by simpa using z.le)⟩

end

end Orbit

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Orbit.phase_family
#print axioms MigrationGeometry.Carrier.Orbit.phase_embedded
#print axioms MigrationGeometry.Carrier.Orbit.Tracking.with_layer
#print axioms MigrationGeometry.Carrier.Orbit.Tracking.fit
#print axioms MigrationGeometry.Carrier.Orbit.threshold
#print axioms MigrationGeometry.Carrier.Orbit.no_crossing
#print axioms MigrationGeometry.Carrier.Orbit.embedded_background
