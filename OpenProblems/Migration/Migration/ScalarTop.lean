import Migration.ScalarAnchor
import Migration.FactorFinal

noncomputable section
open Set MeasureTheory
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
open PhysicalModes GeometricRate
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

private theorem integral_im_eq {g : ℝ → ℂ} (cg : Continuous g) (x : ℝ) :
    (∫ u in (0:ℝ)..x, g u).im = ∫ u in (0:ℝ)..x, (g u).im :=
  (Complex.imCLM.intervalIntegral_comp_comm (μ:=volume) (a:=0) (b:=x)
    (cg.intervalIntegrable ..)).symm

theorem flatPrimitive_im {q : ℝ → ℝ} (cq : Continuous q) (x : ℝ) :
    (flatPrimitive q x).im = verticalProfile q x := by
  have cd : Continuous (fun u => direction (q u)) :=
    ((Complex.continuous_ofReal.comp cq).mul continuous_const).cexp
  simp only [flatPrimitive,verticalProfile,← Complex.ofReal_inv,Complex.sub_im,
    Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,integral_im_eq cd]
  ring

theorem meanOffset_im {q : ℝ → ℝ} (cq : Continuous q) :
    (meanOffset q).im = (∫ u in (0:ℝ)..period, verticalProfile q u)/period := by
  have cd : Continuous (fun u => direction (q u)) :=
    ((Complex.continuous_ofReal.comp cq).mul continuous_const).cexp
  have cp : Continuous (fun x => ∫ u in (0:ℝ)..x, direction (q u)) :=
    continuous_iff_continuousAt.mpr fun x =>
      (intervalIntegral.integral_hasDerivAt_right (cd.intervalIntegrable 0 x)
        cd.stronglyMeasurable.stronglyMeasurableAtFilter cd.continuousAt).continuousAt
  have cf : Continuous (flatPrimitive q) :=
    cp.sub (Complex.continuous_ofReal.mul continuous_const)
  simp only [meanOffset,← Complex.ofReal_inv,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,add_zero,integral_im_eq cf,flatPrimitive_im cq]
  ring

/-- Exact conversion from the centered, normalized profile to physical height. -/
theorem origin_height (P : Panel) {s : ℝ} {c : ℂ}
    (hb : P.b s = atOrigin (P.f s) (P.ρ s) c) (x : ℝ) :
    (P.Y s x).im = c.im + P.ρ s * centeredProfile (P.f s) x := by
  have cf : Continuous (P.f s) := P.sf.continuous.comp (continuous_const.prodMk continuous_id)
  change (P.b s + (P.ρ s:ℂ)*flatPrimitive (P.f s) x).im = _
  simp only [hb,atOrigin,Complex.add_im,Complex.sub_im,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,add_zero,flatPrimitive_im cf,meanOffset_im cf,centeredProfile]
  ring

namespace Fejer

theorem top_scalar (P : Panel) (hp : P.f 0 = endAngle) {c : ℂ}
    (hb : P.b 0 = atOrigin (P.f 0) (P.ρ 0) c)
    (h : c.im + P.ρ 0 * (88598/1000000) ≤ -(7/1000)) :
    ∀ x, (P.Y 0 x).im ≤ -(7/1000) := by
  intro x
  rw [origin_height P hb x,hp]
  exact (add_le_add_right (mul_le_mul_of_nonneg_left (terminal_height x)
    (P.hr 0 P.start).le) _).trans h

end Fejer
end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.flatPrimitive_im
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.meanOffset_im
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.origin_height
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Fejer.top_scalar
