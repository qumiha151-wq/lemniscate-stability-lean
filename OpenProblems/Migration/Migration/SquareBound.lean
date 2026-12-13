import Migration.SquareField
import Migration.SquareJets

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

open Flow PhysicalModes
open NormalJacobi
namespace Square


variable {Y : ℝ → ℂ} {σ : ℝ}

/-- A positive two-by-two matrix on the curve bounds the full quadratic
form on every smooth periodic test function. No second curvature
derivative and no choice of arclength coordinate are needed. -/
theorem Certificate.bound (p : Certificate Y σ)
    (sy : ContDiff ℝ ∞ Y) (reg : ∀ x, deriv Y x ≠ 0) (py : Function.Periodic Y period)
    {z : ℝ → ℝ} (sz : ContDiff ℝ ∞ z) (pz : Function.Periodic z period) :
    σ^4 * (∫ x in (0:ℝ)..period, reducedForm (curvature Y x) (curvatureGradient Y x)
      (z x) (scalarArcJet Y z 1 x) (scalarArcJet Y z 2 x) * speed Y x) ≤
      ∫ x in (0:ℝ)..period, (z x)^2 * speed Y x := by
  let q := fun n : ℕ => fun x => σ^n * scalarArcJet Y z n x
  obtain ⟨cq,pq,dq⟩ := scaled_jets Y z sy reg py sz pz σ
  let j (n : ℕ) : Field Y σ :=
    { val := q n
      grad := q (n+1)
      rate := fun x => by
        apply (dq n x).congr_deriv
        unfold q
        rw [pow_succ]
        field_simp [p.pos.ne']
      cont := cq _
      ends := by simpa only [zero_add] using pq n 0 }
  have cs := (speed_smooth sy reg).continuous
  have zero := zero_flux p (j 0) (j 1) rfl cs
  let F := fun x => reducedForm (curvature Y x) (curvatureGradient Y x)
    (z x) (scalarArcJet Y z 1 x) (scalarArcJet Y z 2 x) * speed Y x
  have cf : Continuous F := by
    have cv := (curvature_smooth sy reg).continuous
    have cw := (curvatureGradient_smooth sy reg).continuous
    have u := sz.continuous
    have v := (scalarArcJet_smooth sy reg sz 1).continuous
    have w := (scalarArcJet_smooth sy reg sz 2).continuous
    unfold F reducedForm
    fun_prop
  have cz : Continuous (fun x => z x ^ 2 * speed Y x) := (sz.continuous.pow 2).mul cs
  have cg : Continuous (fun x => total p (j 0) (j 1) x * speed Y x) := (total_cont p (j 0) (j 1)).mul cs
  rw [←intervalIntegral.integral_const_mul]
  apply le_trans _ (le_of_eq (b:=∫ x in (0:ℝ)..period, (z x)^2 * speed Y x)
    (show (∫ x in (0:ℝ)..period, (z x)^2 * speed Y x + total p (j 0) (j 1) x * speed Y x) =
      _ from by rw [intervalIntegral.integral_add (cz.intervalIntegrable ..)
        (cg.intervalIntegrable ..),zero,add_zero]))
  apply intervalIntegral.integral_mono_on (μ:=volume) period_pos.le
    ((continuous_const.mul cf).intervalIntegrable ..) ((cz.add cg).intervalIntegrable ..)
  intro x hx
  have pt := complete (p.matrix x hx) (z x) (σ*scalarArcJet Y z 1 x) (σ^2*scalarArcJet Y z 2 x)
  rw [rescale] at pt
  have e : total p (j 0) (j 1) x = quadraticRate (p.a.val x) (p.b.val x) (p.c.val x)
      (p.a.grad x) (p.b.grad x) (p.c.grad x) (z x) (σ*scalarArcJet Y z 1 x)
      (σ^2*scalarArcJet Y z 2 x) := by
    simp only [total,j,q,pow_zero,one_mul,scalarArcJet,pow_one]
  simp only [Pi.mul_apply, Pi.add_apply, F]
  rw [e,←add_mul,←mul_assoc]
  exact mul_le_mul_of_nonneg_right pt (norm_nonneg _)

end Square

end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square.Certificate.bound
