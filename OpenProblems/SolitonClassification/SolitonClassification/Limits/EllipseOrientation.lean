import SolitonClassification.Limits.NoParallel
import SolitonClassification.Limits.StressArgument
import SolitonClassification.Limits.Ellipse

/-! # The direction of stress avoids the antipode of an oriented circular reference -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

theorem spin_sign {σ : ℝ} (s : σ=1 ∨ σ= -1) (x : ℝ) :
    spin (σ*x)=(cos x:ℂ)+((σ*sin x:ℝ):ℂ)*Complex.I := by
  rw [spin_eq]
  rcases s with rfl|rfl <;> simp [cos_neg,sin_neg]

theorem oriented_nonzero {B Y : ℂ} {σ b : ℝ} (p : B≠0) (u : 0<b)
    (s : σ=1 ∨ σ= -1) (j : σ*(Y/B).im≤0) (x : ℝ) :
    B*cos x-Y*sin x≠ -(b:ℂ)*spin (σ*x)*B := by
  intro h
  have e : (cos x:ℂ)-Y/B*sin x= -(b:ℂ)*spin (σ*x) := by
    apply mul_right_cancel₀ p
    rw [show ((cos x:ℂ)-Y/B*sin x)*B=B*cos x-Y*sin x by field_simp,h]
  rw [spin_sign s] at e
  have i := congrArg Complex.im e
  simp only [Complex.sub_im,Complex.mul_im,Complex.add_im,Complex.neg_im,Complex.neg_re,
    Complex.I_im,Complex.I_re,Complex.ofReal_re,Complex.ofReal_im,mul_one,mul_zero,
    zero_mul,zero_add,add_zero,neg_zero,zero_sub] at i
  have q : (Y/B).im≠b*σ := by
    intro z
    rw [z] at j
    rcases s with rfl|rfl <;> linarith
  have z : sin x=0 := (mul_eq_zero.mp (show ((Y/B).im-b*σ)*sin x=0 by
    linarith)).resolve_left (sub_ne_zero.mpr q)
  have k := congrArg Complex.re e
  simp only [z,mul_zero,Complex.ofReal_zero,zero_mul,sub_zero,add_zero,neg_mul,
    Complex.neg_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im] at k
  have v : cos x=0 := (mul_eq_zero.mp (show (1+b)*cos x=0 by linarith)).resolve_left
    (by positivity)
  nlinarith [sin_sq_add_cos_sq x]

theorem Ellipse.orientation {Y W : ℝ → ℂ} (e : Ellipse Y W) :
    ∃ σ : ℝ, (σ=1 ∨ σ= -1) ∧
      ∀ t, axis W t ≠ -(spin (σ*angleFrom W 0 t)*axis W 0) := by
  let y := (Y 0/companion W 0).im
  obtain ⟨σ,h,j⟩ : ∃ σ : ℝ, (σ=1 ∨ σ= -1) ∧ σ*y≤0 := by
    rcases le_total y 0 with i|i
    · exact ⟨1,.inl rfl,by linarith⟩
    exact ⟨-1,.inr rfl,by linarith⟩
  have m (x : ℝ) := (e.2.2.2.2.2.2 x).1
  have p : companion W 0≠0 := norm_ne_zero_iff.mp (by
    rw [e.2.2.1];have := omega0_pos;positivity)
  refine ⟨σ,h,fun t k => ?_⟩
  let b := radius W t/radius W 0
  have i := radius_pos (m 0)
  have r : 0<b := div_pos (radius_pos (m t)) i
  apply oriented_nonzero p r h (show σ*(Y 0/companion W 0).im≤0 from j) (angleFrom W 0 t)
  rw [←(e.2.2.2.2.2.2 t).2.2,companion_axis (m t),companion_axis (m 0),k]
  unfold b
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr i.ne']

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ellipse.orientation
