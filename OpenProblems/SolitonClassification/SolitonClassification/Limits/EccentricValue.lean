import SolitonClassification.Limits.InitialCore

/-! # The initial complex observation and the normalized imaginary drift on the limiting ellipse -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Selected
namespace Ellipse
variable {Y W : ℝ → ℂ} (e : Ellipse Y W)

open Convergence

variable {σ : ℝ} (j : Signed Y W σ) (a : Trace Y W)
include e j a

theorem initial_value :
    let z := observed Y W
    (z.w 0*f₀ (z.x 0) (z.y 0):ℝ)+(↑(z.w 0*g₀ (z.x 0) (z.y 0):ℝ):ℂ)*Complex.I=
      ↑(3*γ*(1-ratio Y^2):ℝ) := by
  have n := e.ratio_bounds.1
  obtain ⟨u,v⟩ := e.components j 0
  simp only [polar,angle_self,Bearing.zero,x,Selected.y,mul_zero,sin_zero,cos_zero,mul_one] at u v
  have t : Selected.amplitude (ratio Y)-major (ratio Y)= -D*ratio Y := by
    rw [Selected.amplitude,major];field_simp;ring
  rw [t] at v
  have s : σ^2=1 := by rcases j.1 with rfl|rfl <;> norm_num
  have h : (observed Y W).w 0=1 := a.peak
  simp only [h,u,v,f₀,g₀,mul_pow,s,neg_sq,D_sq]
  push_cast;ring

omit j a in
theorem initial_ne (h : ratio Y≠1) : (3*γ*(1-ratio Y^2):ℝ)≠0 := by
  have i := pow_lt_one₀ e.ratio_bounds.1.le (lt_of_le_of_ne e.ratio_bounds.2 h)
    (by decide : (2:ℕ)≠0)
  exact (mul_pos (mul_pos (by norm_num) γ_pos) (sub_pos.mpr i)).ne'

theorem normalized_im {L : ℝ} {k : ℕ} (w : angleFrom W 0 L=k*π) (h : ratio Y≠1) :
    ((∫ s in (0:ℝ)..L, (observed Y W).density s)/↑(3*γ*(1-ratio Y^2):ℝ)).im=
      coefficient (ratio Y)*(2*(σ*angleFrom W 0 L)) := by
  rw [Complex.div_ofReal_im,e.integral a j w,w,coefficient,Selected.amplitude]
  have r := e.ratio_bounds.1
  have p := omega0_pos
  have b := D_pos
  have d : 1-ratio Y^2≠0 :=
    right_ne_zero_of_mul (e.initial_ne h)
  rw [←D_sq]
  field_simp
  ring

end Ellipse

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ellipse.initial_value
#print axioms ClosedSimilarity.Limits.Ellipse.initial_ne
#print axioms ClosedSimilarity.Limits.Ellipse.normalized_im
