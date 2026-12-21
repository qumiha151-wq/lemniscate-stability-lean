import Migration.Carrier.LongApproximation

/-! # The real differential of the phase law, without choosing an angle -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Modulation
variable {z a v : ℝ → ℂ} {s : ℝ} {h j w : ℂ}

theorem conj_d (d : HasDerivAt z h s) :
    HasDerivAt (fun r => conj (z r)) (conj h) s :=
  Complex.conjCLE.hasFDerivAt.comp_hasDerivAt s d

theorem re_d (d : HasDerivAt z h s) :
    HasDerivAt (fun r => (z r).re) h.re s :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt s d

theorem im_d (d : HasDerivAt z h s) :
    HasDerivAt (fun r => (z r).im) h.im s :=
  Complex.imCLM.hasFDerivAt.comp_hasDerivAt s d

theorem transverse_d (d : HasDerivAt z h s) (x : ℝ) :
    HasDerivAt (fun r => transverse x (z r)) (transverse x h) s :=
  im_d (d.const_mul _)

def rateD (z a h j : ℂ) :=
  phaseRate z j - phaseRate z a * (h/z + 3*conj (h/z))

def linearPhase (z a h j w : ℂ) := w - rateD z a h j

theorem phase_d (d : HasDerivAt z h s) (f : HasDerivAt a j s) (u : z s ≠ 0) :
    HasDerivAt (fun r => phaseRate (z r) (a r)) (rateD (z s) (a s) h j) s := by
  have b : conj (z s) ≠ 0 := by simpa using u
  apply ((conj_d f).div (d.mul ((conj_d d).pow 3)) (mul_ne_zero u (pow_ne_zero 3 b))).congr_deriv
  unfold rateD phaseRate
  simp only [map_div₀,Pi.pow_apply,Pi.mul_apply]
  norm_num
  field_simp

theorem phase_residual_d (d : HasDerivAt z h s) (f : HasDerivAt a j s)
    (g : HasDerivAt v w s) (u : z s ≠ 0) :
    HasDerivAt (fun r => v r - phaseRate (z r) (a r)) (linearPhase (z s) (a s) h j w) s :=
  g.sub (phase_d d f u)

end Modulation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Modulation.conj_d
#print axioms MigrationGeometry.Carrier.Modulation.transverse_d
#print axioms MigrationGeometry.Carrier.Modulation.phase_d
#print axioms MigrationGeometry.Carrier.Modulation.phase_residual_d
