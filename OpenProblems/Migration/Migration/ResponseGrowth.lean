import Migration.ResponseBalance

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

/-- The majorant can vary in time. Only its primitive enters the result. -/
theorem primitive_bound {E P : ℝ → ℝ} {T : ℝ} (ht : 0 ≤ T)
    (ce : ContinuousOn E (Icc 0 T)) (cp : ContinuousOn P (Icc 0 T))
    (de : ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ E t)
    (dp : ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ P t)
    (rate : ∀ t ∈ Ioo 0 T, deriv E t ≤ deriv P t * E t) :
    E T ≤ E 0 * Real.exp (P T - P 0) := by
  let g := fun t => E t * Real.exp (-P t)
  have d (t : ℝ) (h : t ∈ Ioo 0 T) : HasDerivAt g
      (deriv E t * Real.exp (-P t) + E t * (Real.exp (-P t) * -deriv P t)) t :=
    (de t h).hasDerivAt.mul (dp t h).hasDerivAt.neg.exp
  have anti : AntitoneOn g (Icc 0 T) := by
    have cg : ContinuousOn g (Icc 0 T) := ce.mul (Real.continuous_exp.comp_continuousOn cp.neg)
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

open Flow GeometricRate
open Flow.SmoothPeriodicImmersion

variable {γ : ℝ → ℝ → ℂ} {r : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
  {B : Members} {A : ℝ → ℝ → ℝ → ℝ}

namespace Evolution

def defect (γ : ℝ → ℝ → ℂ) (c s x : ℝ) :=
  inner ℝ (deriv (fun a => γ a x) s) (normal (γ s) x) - c * force (γ s) x

def defectMass (γ : ℝ → ℝ → ℂ) (c s : ℝ) :=
  ∫ x in (0:ℝ)..PhysicalModes.period, (defect γ c s x)^2 * speed (γ s) x

theorem at_launch (p : Evolution γ r f B A) (s c : ℝ) :
    mass B c s 0 = defectMass γ c s := by
  unfold mass defectMass
  simp only [p.response_initial,((p.orbits s).motion 1 zero_lt_one).2.1,defect]

theorem mass_bound (p : Evolution γ r f B A)
    (sf : ContDiff ℝ ∞ (Function.uncurry f)) (sr : ContDiff ℝ ∞ r)
    (sb : ContDiff ℝ ∞ (fun s => γ s 0))
    (hr : ∀ s, 0 < r s) (pf : ∀ s, Function.Periodic (f s) PhysicalModes.period)
    (pg : ∀ s, Function.Periodic (γ s) PhysicalModes.period)
    (vel : ∀ s x, HasDerivAt (γ s) ((r s:ℂ)*direction (f s x)) x)
    (s c : ℝ) {T : ℝ} (hT : 0 ≤ T) {P : ℝ → ℝ}
    (cp : ContinuousOn P (Icc 0 T)) (dp : ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ P t)
    (rate : ∀ t ∈ Ioo 0 T, 2*form B c s t ≤ deriv P t * mass B c s t) :
    mass B c s T ≤ defectMass γ c s * Real.exp (P T - P 0) := by
  rw [←p.at_launch s c]
  exact primitive_bound hT (p.mass_continuous sf sr sb hr pf pg vel s c hT) cp
    (fun _ h => (p.mass_rate s c h.1).differentiableAt) dp
    (fun t h => (p.mass_rate s c h.1).deriv.trans_le (rate t h))

end Evolution

end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.primitive_bound
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Evolution.at_launch
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Evolution.mass_bound
