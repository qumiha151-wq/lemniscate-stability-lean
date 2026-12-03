import SolitonClassification.MirrorAxisCollision
import SolitonClassification.RationalSeamMotion

noncomputable section
open Set Complex SolitonClassification.Rotating ClosedSimilarity.SixfoldSector
namespace ClosedSimilarity.AxisReturn.Sixfold.Tape

theorem distinct_mirror_lines {a b : ℝ} (hab : a < b) (hlen : b-a < Real.pi)
    {z : ℂ} (nz : z ≠ 0) (za : (phase (-a)*z).im = 0) :
    (phase (-b)*z).im ≠ 0 := by
  let w := phase (-a)*z
  have wn : w ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) nz
  have wi : w.im = 0 := za
  have wr : w.re ≠ 0 := by
    intro e
    exact wn (Complex.ext e wi)
  have e : phase (-b)*z = phase (a-b)*w := by
    rw [show -b = (a-b)+(-a) by ring,phase_add,mul_assoc]
  have sine : (phase (a-b)).im ≠ 0 := by
    have pos := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hab) hlen
    have phase_im (t : ℝ) : (phase t).im=Real.sin t := by
      simp [phase,Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin]
    rw [phase_im,show a-b = -(b-a) by ring,Real.sin_neg]
    exact neg_ne_zero.mpr pos.ne'
  rw [e,Complex.mul_im,wi,mul_zero,zero_add]
  exact mul_ne_zero sine wr

theorem plotted_norm_squared (u : Triple) (s : ℝ) :
    ‖Geometry.plotted u s‖^2 = (rotatingP (seed u) s)^2 + (rotatingQ (seed u) s)^2 := by
  change ‖(⟨-rotatingP (seed u) s,rotatingQ (seed u) s⟩:ℂ)*
    phase (rotatingAngle (seed u) s)‖^2 = _
  rw [norm_mul,show ‖phase (rotatingAngle (seed u) s)‖=1 by simp [phase,Complex.norm_exp],
    mul_one,Complex.sq_norm,Complex.normSq_apply]
  change (-(rotatingP (seed u) s))*(-(rotatingP (seed u) s))+
    rotatingQ (seed u) s*rotatingQ (seed u) s = _
  ring

theorem norm_plotted_int_shift {u : Triple} (hu : u∈box) {δ : ℝ}
    (root : residual δ u=0) (j : ℤ) (s : ℝ) :
    ‖Geometry.plotted u (s+(j:ℝ)*(2*u 2))‖=‖Geometry.plotted u s‖ := by
  rw [plotted_int_shift hu root,norm_mul]
  simp [phase,Complex.norm_exp]

end ClosedSimilarity.AxisReturn.Sixfold.Tape
#print axioms ClosedSimilarity.AxisReturn.Sixfold.Tape.distinct_mirror_lines
#print axioms ClosedSimilarity.AxisReturn.Sixfold.Tape.plotted_norm_squared
