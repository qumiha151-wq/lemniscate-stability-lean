import SolitonClassification.Ray.ParallelStress

/-! # Solving the radial averaged equations up to any point of the first component -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray
namespace Departure

variable {z : ℕ → Motion} {Y W : ℝ → ℂ} (h : Departure z Y W)
include h

variable {b : ℝ} (v : ∀ t ∈ Ioc 0 b, 0 < ‖W t‖)
include v

theorem radial_d {t : ℝ} (i : t ∈ Ioc 0 b) :
    HasDerivAt W (-(2:ℂ)/3 * Y t) t ∧ HasDerivAt (axis W) 0 t := by
  have l := v t i
  obtain ⟨k,g⟩ := zero_parallel l (h.area_zero i.1 (fun s j => v s ⟨j.1,j.2.trans i.2⟩))
  have d : HasDerivAt W (-(2:ℂ)/3 * Y t) t := by
    apply (h.conv.stress_rate l).congr_deriv
    rw [g]
    ring
  refine ⟨d,fixed_axis l d ?_⟩
  simp only [map_mul,map_div₀,map_neg,map_ofNat]
  linear_combination -(2:ℂ)/3*k

theorem axial {t : ℝ} (i : t ∈ Ioc 0 b) : axis W b = axis W t :=
  fixed_tail (fun _ j => (h.radial_d v j).2) t i

theorem line {t : ℝ} (i : t ∈ Ioc 0 b) :
    Y t = Y 0 + axis W b*γ*t := by
  have d (s) (j : s ∈ Ioc 0 t) :
      HasDerivAt (fun r : ℝ => Y r - axis W b*γ*r) 0 s := by
    have e : s ∈ Ioc 0 b := ⟨j.1,j.2.trans i.2⟩
    apply ((h.conv.velocity (v _ e)).sub
      ((hasDerivAt_id' s).ofReal_comp.const_mul (axis W b*γ))).congr_deriv
    rw [h.axial v e]
    simp
  have k := fixed_from_zero i.1 (by have := h.yc; fun_prop) d
  simp only [Complex.ofReal_zero,mul_zero,sub_zero] at k
  exact sub_eq_iff_eq_add.mp k

theorem polynomial (p : 0 < b) :
    W b = -(2:ℂ)/3*Y 0*b - axis W b*γ*b^2/3 := by
  let F (r : ℝ) := W r + (2:ℂ)/3*Y 0*r + axis W b*γ*r^2/3
  have d (t) (i : t ∈ Ioc 0 b) : HasDerivAt F 0 t := by
    have e := (hasDerivAt_id' t).ofReal_comp
    apply ((((h.radial_d v i).1).add (e.const_mul ((2:ℂ)/3*Y 0))).add
      (((e.pow 2).const_mul (axis W b*γ)).div_const 3)).congr_deriv
    rw [h.line v i]
    simp
    ring
  have y := fixed_from_zero p (by unfold F; have := h.wc; fun_prop) d
  simp [F,h.zero] at y
  linear_combination y

end Departure

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Departure.radial_d
#print axioms ClosedSimilarity.Limits.Ray.Departure.line
#print axioms ClosedSimilarity.Limits.Ray.Departure.polynomial
