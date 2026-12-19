import SolitonClassification.Limits.EllipseOrientation
import SolitonClassification.Limits.HalfRevolution

/-! # At an equal-axis ellipse the reference spin is the actual frame -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

theorem right_angle_units {B Y : ℂ} (i : B≠0) (h : inner ℝ B Y=0)
    (k : ‖Y‖=‖B‖) : Y=Complex.I*B ∨ Y= -Complex.I*B := by
  rw [Complex.inner,Complex.mul_re,Complex.conj_re,Complex.conj_im] at h
  have a : (Y/B).re=0 := by
    rw [Complex.div_re,←add_div]
    exact div_eq_zero_iff.mpr (.inl (by linarith))
  have v : ‖Y/B‖=1 := by rw [norm_div,k,div_self (norm_ne_zero_iff.mpr i)]
  have b : (Y/B).im^2=1 := by
    have j := Complex.normSq_eq_norm_sq (Y/B)
    rw [Complex.normSq_apply,v,a] at j
    nlinarith
  rcases sq_eq_one_iff.mp b with d|d
  · exact .inl ((div_eq_iff i).mp (Complex.ext a d))
  right
  apply (div_eq_iff i).mp
  exact Complex.ext (by simpa using a) (by simpa using d)

theorem Ellipse.circle_frame {Y W : ℝ → ℂ} (e : Ellipse Y W) (v : ratio Y=1)
    {σ : ℝ} (i : σ=1 ∨ σ= -1)
    (b : ∀ x, axis W x≠ -(spin (σ*angleFrom W 0 x)*axis W 0)) :
    Y 0= -(σ:ℂ)*Complex.I*companion W 0 := by
  obtain ⟨t,m⟩ := e.2.2.2.2.2.1 (π/2)
  have c := (e.2.2.2.2.2.2 t).2.2
  rw [m,cos_pi_div_two,sin_pi_div_two,Complex.ofReal_zero,Complex.ofReal_one,
    mul_zero,mul_one,zero_sub] at c
  have j : radius W t=radius W 0 := by
    rw [e.weight,e.weight,v,m,angle_self]
    simp [ovalWeight]
  have k : ‖Y 0‖=‖companion W 0‖ := by
    rw [e.2.2.1]
    exact (div_eq_one_iff_eq D_pos.ne').mp v
  have y := b t
  rw [m,spin_sign i,cos_pi_div_two,sin_pi_div_two,mul_one,Complex.ofReal_zero,zero_add] at y
  have r (x : ℝ) := (e.2.2.2.2.2.2 x).1
  have q : Y 0≠(σ:ℂ)*Complex.I*companion W 0 := by
    intro h
    rw [h,companion_axis (r t),companion_axis (r 0),j] at c
    apply y
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr
      (mul_pos (mul_pos (show (0:ℝ)<3 by norm_num) omega0_pos) (radius_pos (r 0))).ne')
    rw [c];ring
  have w : companion W 0≠0 := norm_pos_iff.mp (k ▸ e.1)
  rcases right_angle_units w e.2.2.2.1 k with f|f <;> rcases i with rfl|rfl <;>
    simp_all only [Complex.ofReal_one,Complex.ofReal_neg,one_mul,neg_mul,neg_neg] <;> contradiction

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ellipse.circle_frame
