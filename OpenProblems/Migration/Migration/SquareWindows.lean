import Migration.SquareRate
import Migration.HeightWeightFinal

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel
open Filter
open scoped Topology
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false


open PhysicalModes
namespace AngleRecovery

namespace Parametric

open Flow GeometricRate
open Flow.SmoothPeriodicImmersion

variable {γ : ℝ → ℝ → ℂ} {r : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
  {B : Members} {A : ℝ → ℝ → ℝ → ℝ}


open Evolution

theorem window_bound {E P : ℝ → ℝ} {a T : ℝ} (ht : a ≤ T)
    (ce : ContinuousOn E (Icc a T)) (cp : ContinuousOn P (Icc a T))
    (de : ∀ t ∈ Ioo a T, DifferentiableAt ℝ E t)
    (dp : ∀ t ∈ Ioo a T, DifferentiableAt ℝ P t)
    (rate : ∀ t ∈ Ioo a T, deriv E t ≤ deriv P t * E t) :
    E T ≤ E a * Real.exp (P T - P a) := by
  let g := fun t => E t * Real.exp (-P t)
  have d (t : ℝ) (h : t ∈ Ioo a T) : HasDerivAt g
      (deriv E t * Real.exp (-P t) + E t * (Real.exp (-P t) * -deriv P t)) t :=
    (de t h).hasDerivAt.mul (dp t h).hasDerivAt.neg.exp
  have anti : AntitoneOn g (Icc a T) := by
    have cg : ContinuousOn g (Icc a T) := ce.mul (Real.continuous_exp.comp_continuousOn cp.neg)
    apply antitoneOn_of_deriv_nonpos (convex_Icc ..) cg
    · rw [interior_Icc]
      exact fun t h => (d t h).differentiableAt.differentiableWithinAt
    · intro t h
      rw [interior_Icc] at h
      rw [(d t h).deriv]
      linarith only [mul_le_mul_of_nonneg_right (rate t h) (Real.exp_pos (-P t)).le]
  have h := anti (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  dsimp only [g] at h
  rw [Real.exp_neg,←div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)] at h
  rw [mul_assoc,←Real.exp_add,neg_add_eq_sub] at h
  exact h


/-- A physical history can be split at any finite list of times.
The rate is for the squared norm. Witnesses need only exist at interior
times, and can change without any regularity in the time variable. -/
inductive Windows (X : ℝ → ℝ → ℂ) : ℝ → ℝ → Prop where
  | start : Windows X 0 0
  | step {a b e w : ℝ} {P : ℝ → ℝ} (old : Windows X a e) (ha : 0 ≤ a) (ab : a ≤ b)
      (cp : ContinuousOn P (Icc a b)) (dp : ∀ u ∈ Ioo a b, DifferentiableAt ℝ P u)
      (slice : ∀ u ∈ Ioo a b, Controls (X u) (deriv P u)) (bound : P b - P a ≤ w) :
      Windows X b (e+w)

theorem Evolution.mass_windows (p : Evolution γ r f B A)
    (sf : ContDiff ℝ ∞ (Function.uncurry f)) (sr : ContDiff ℝ ∞ r)
    (sb : ContDiff ℝ ∞ (fun s => γ s 0))
    (hr : ∀ s, 0 < r s) (pf : ∀ s, Function.Periodic (f s) PhysicalModes.period)
    (pg : ∀ s, Function.Periodic (γ s) PhysicalModes.period)
    (vel : ∀ s x, HasDerivAt (γ s) ((r s:ℂ)*direction (f s x)) x)
    (s c : ℝ) {T E : ℝ} (wnd : Windows (B s).position T E) :
    mass B c s T ≤ defectMass γ c s * Real.exp E := by
  induction wnd with
  | start => rw [p.at_launch,Real.exp_zero,mul_one]
  | @step a b e w P _ ha ab cp dp slice bound ih =>
    have cont := (p.mass_continuous sf sr sb hr pf pg vel s c (ha.trans ab)).mono
      (Icc_subset_Icc_left ha)
    have h := window_bound ab cont cp
      (fun _ hu => (p.mass_rate s c (ha.trans_lt hu.1)).differentiableAt) dp
      (fun u hu => (p.mass_rate s c (ha.trans_lt hu.1)).deriv.trans_le
        (p.rate_of_matrix s c (ha.trans_lt hu.1) (slice u hu)))
    rw [Real.exp_add,←mul_assoc]
    exact h.trans (mul_le_mul ih (Real.exp_le_exp.mpr bound) (Real.exp_pos _).le
      ((response_variation_nonneg B c s a).trans ih))

theorem FromLaunch.segment_of_windows (p : FromLaunch γ r f B A)
    (sb : ContDiff ℝ ∞ (fun s => γ s 0))
    (sf : ContDiff ℝ ∞ (Function.uncurry f)) (sr : ContDiff ℝ ∞ r)
    (hr : ∀ s, 0 < r s) (pf : ∀ s, Function.Periodic (f s) PhysicalModes.period)
    (pg : ∀ s, Function.Periodic (γ s) PhysicalModes.period)
    (vel : ∀ s x, HasDerivAt (γ s) ((r s:ℂ)*direction (f s x)) x)
    {t : ℝ → ℝ} (ct : ContinuousOn t (Ici 0)) (t0 : 0 ≤ t 0)
    (pos : ∀ s, 0 < s → 0 < t s) (sm : ContDiffOn ℝ ∞ t (Ioi 0))
    {S : ℝ} (hs : 0 < S)
    (bend : ∀ a ∈ Ioc 0 S, jetEn 1 (f a) ≤ 400^2 * r a)
    {L : ℝ → ℝ} (cl : ContinuousOn L (Icc 0 S))
    (dl : ∀ a ∈ Ioo 0 S, DifferentiableAt ℝ L a)
    (inc : ∀ a ∈ Ioo 0 S, 0 ≤ deriv L a)
    {E : ℝ → ℝ}
    (wnd : ∀ a ∈ Ioo 0 S, Windows (B a).position (t a) (E a))
    (source : ∀ a ∈ Ioo 0 S, defectMass γ (deriv t a) a *
      Real.exp (E a) ≤ (deriv L a)^2) :
    Segment ((B 0).position (t 0)) ((B S).position (t S)) (L S - L 0) := by
  apply p.segment sf sr hr pf pg vel ct t0 pos sm hs bend cl dl inc
  intro a ha
  exact (p.mass_windows sf sr sb hr pf pg vel a (deriv t a) (wnd a ha)).trans (source a ha)

end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Evolution.mass_windows
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.FromLaunch.segment_of_windows
