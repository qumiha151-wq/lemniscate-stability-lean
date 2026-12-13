import Migration.SquareClock
import Migration.PhysicalRelabelForce

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric

open Flow PhysicalModes Evolution
set_option backward.isDefEq.respectTransparency false

variable {Y : ℝ → ℝ → ℂ} {L : ℝ → ℝ → ℝ}

/-- The parameter derivative of a moving label adds only a tangential term. -/
private theorem label_derivative (sy : ContDiff ℝ ∞ (Function.uncurry Y))
    (sl : ContDiff ℝ ∞ (Function.uncurry L)) (s x : ℝ) :
    deriv (fun a => Y a (L a x)) s = deriv (fun a => Y a (L s x)) s +
      deriv (fun a => L a x) s • deriv (Y s) (L s x) := by
  let D := fderiv ℝ (Function.uncurry Y) (s,L s x)
  have d : HasFDerivAt (Function.uncurry Y) D (s,L s x) :=
    (sy.differentiable (by simp) _).hasFDerivAt
  have h : ContDiff ℝ ∞ (fun a => L a x) := sl.comp (contDiff_id.prodMk contDiff_const)
  have e := d.comp_hasDerivAt s ((hasDerivAt_id s).prodMk
    (h.differentiable (by simp) s).hasDerivAt)
  have a : deriv (fun a => Y a (L s x)) s = D (1,0) := by
    have q := d.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s (L s x)))
    exact q.deriv
  have b : deriv (Y s) (L s x) = D (0,1) := by
    have q := d.comp_hasDerivAt (L s x)
      ((hasDerivAt_const (L s x) s).prodMk (hasDerivAt_id (L s x)))
    exact q.deriv
  have sum (v : ℝ) : ((1:ℝ),v) = ((1:ℝ),(0:ℝ)) + v • (0,1) := by ext <;> simp
  refine e.deriv.trans ?_
  rw [a,b,sum,map_add,map_smul]

/-- Pointwise covariance of the normal defect, including a variable material label. -/
theorem defect_relabel_point (sy : ContDiff ℝ ∞ (Function.uncurry Y))
    (reg : ∀ s x, deriv (Y s) x ≠ 0) (sl : ContDiff ℝ ∞ (Function.uncurry L))
    (pos : ∀ s x, 0 < deriv (L s) x) (s c x : ℝ) :
    defect (fun a => Y a ∘ L a) c s x = defect Y c s (L s x) := by
  have dy : ContDiff ℝ ∞ (Y s) := sy.comp (contDiff_const.prodMk contDiff_id)
  have dl : ContDiff ℝ ∞ (L s) := sl.comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨_,N,F⟩ := finite_relabel_force (dy.of_le (by decide)) (reg s)
    (dl.differentiable (by simp)) (pos s)
  unfold defect
  rw [N,F]
  simp only [Function.comp_apply, label_derivative sy sl,
    (position_hasDerivAt dy (reg s) (L s x)).deriv, inner_add_left, real_inner_smul_left,
    tangent_normal_orthogonal, mul_zero, add_zero]

theorem defect_smooth (sy : ContDiff ℝ ∞ (Function.uncurry Y))
    (reg : ∀ s x, deriv (Y s) x ≠ 0) (c s : ℝ) :
    ContDiff ℝ ∞ (defect Y c s) := by
  have dy : ContDiff ℝ ∞ (Y s) := sy.comp (contDiff_const.prodMk contDiff_id)
  have dp := joint_smooth_deriv_time (f := Y) isOpen_univ sy.contDiffOn
  have d : ContDiff ℝ ∞ (fun x => deriv (fun a => Y a x) s) :=
    joint_smooth_space_slice (f := fun r x => deriv (fun a => Y a x) r) dp (mem_univ s)
  exact (d.inner ℝ (normal_smooth dy (reg s))).sub
    (contDiff_const.mul (force_smooth dy (reg s)))

/-- The squared normal defect integrated against arclength is independent
of smooth orientation-preserving, parameter-dependent labels fixing zero. -/
theorem defect_relabel (sy : ContDiff ℝ ∞ (Function.uncurry Y))
    (reg : ∀ s x, deriv (Y s) x ≠ 0) (sl : ContDiff ℝ ∞ (Function.uncurry L))
    (pos : ∀ s x, 0 < deriv (L s) x) (zero : ∀ s, L s 0 = 0)
    (shift : ∀ s x, L s (x + period) = L s x + period) (s c : ℝ) :
    defectMass (fun a => Y a ∘ L a) c s = defectMass Y c s := by
  have dy : ContDiff ℝ ∞ (Y s) := sy.comp (contDiff_const.prodMk contDiff_id)
  have dl : ContDiff ℝ ∞ (L s) := sl.comp (contDiff_const.prodMk contDiff_id)
  have hp : L s period = period := by simpa only [zero s,zero_add] using shift s 0
  have changeVar := intervalIntegral.integral_comp_mul_deriv
    (a := 0) (b := period) (f := L s) (f' := deriv (L s))
    (g := fun y => (defect Y c s y)^2 * speed (Y s) y)
    (fun x _ => (dl.differentiable (by simp) x).hasDerivAt)
    (contDiff_infty_iff_deriv.mp dl).2.continuous.continuousOn
    (((defect_smooth sy reg c s).continuous.pow 2).mul (speed_smooth dy (reg s)).continuous)
  rw [zero s,hp] at changeVar
  unfold defectMass
  refine Eq.trans ?_ changeVar
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only [Function.comp_apply]
  rw [defect_relabel_point sy reg sl pos,
    MaterialGauge.relabel_speed (dy.differentiable (by simp)) (dl.differentiable (by simp)) (pos s)]
  ring

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric

#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.defect_relabel_point
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.defect_smooth
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.defect_relabel
