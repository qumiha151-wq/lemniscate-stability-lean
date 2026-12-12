import LengthGrowth.ActualFlow.ShortSmooth

/-! The normalized quarter-arc curvature equation, specialized to a rotating
profile. The integral fixes the tangential velocity at the origin. -/

noncomputable section
open Filter Topology
namespace LengthGrowth.RotatingFront

namespace Quarter

/-- Tangential velocity in normalized arclength coordinates. -/
def G (u : ℝ → ℝ) (s : ℝ) : ℝ :=
  -u s * deriv u s + ∫ r in (0:ℝ)..s, (deriv u r)^2 + (1 - (u r)^4) / 2

/-- Fourth-order curvature operator on a quarter arc. -/
def B (u : ℝ → ℝ) (s : ℝ) : ℝ :=
  -deriv (deriv (deriv (deriv u))) s - 5/2 * (u s)^2 * deriv (deriv u) s
    - 3 * u s * (deriv u s)^2 - 1/2 * (u s)^5 + 1/2 * u s + G u s * deriv u s

end Quarter

namespace Profile
variable (a : Profile)

theorem k_first : deriv a.k = a.p :=
  funext fun s => (a.dk s).deriv

theorem k_second : deriv (deriv a.k) = fun s => a.F s - (a.k s)^3 / 2 := by
  rw [a.k_first]
  exact funext fun s => (a.dp s).deriv

theorem k_third : deriv (deriv (deriv a.k)) =
    fun s => a.k s * a.G s + a.w - 3 * (a.k s)^2 * a.p s / 2 := by
  rw [a.k_second]
  funext s
  apply HasDerivAt.deriv
  apply ((a.dF s).sub (((a.dk s).pow 3).div_const 2)).congr_deriv
  ring

theorem k_fourth : deriv (deriv (deriv (deriv a.k))) =
    fun s => a.p s * a.G s + a.k s * (1/2 - a.k s * a.F s)
      - 3 * a.k s * (a.p s)^2 - 3 * (a.k s)^2 * (a.F s - (a.k s)^3 / 2) / 2 := by
  rw [a.k_third]
  funext s
  apply HasDerivAt.deriv
  apply ((((a.dk s).mul (a.dG s)).add_const a.w).sub
    (((((a.dk s).pow 2).const_mul 3).mul (a.dp s)).div_const 2)).congr_deriv
  simp only [Pi.pow_apply]
  ring

private theorem primitive_deriv (s : ℝ) :
    HasDerivAt (fun r => a.G r + a.k r * a.p r)
      ((a.p s)^2 + (1 - (a.k s)^4) / 2) s := by
  apply ((a.dG s).add ((a.dk s).mul (a.dp s))).congr_deriv
  ring

end Profile

namespace Matching.Front
variable {a : Profile} (h : Front a)
include h

/-- The integral definition has no additive constant for a front. -/
theorem G_formula : Quarter.G a.k = a.G := by
  funext s
  have ck := a.smooth.1.continuous
  have cp := a.smooth.2.1.continuous
  have c : Continuous (fun r => (a.p r)^2 + (1 - (a.k r)^4) / 2) := by fun_prop
  rw [Quarter.G, a.k_first, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ => a.primitive_deriv r) (c.intervalIntegrable 0 s), h.origin.1, h.origin.2.2]
  ring

theorem left_boundary : a.k 0 = 0 ∧ deriv (deriv a.k) 0 = 0 := by
  refine ⟨h.origin.1, ?_⟩
  simp [a.k_second, h.origin.1, h.origin.2.1]

/-- Stationarity holds on the entire line, hence also on the positive half-line. -/
theorem stationary : Quarter.B a.k = 0 := by
  funext s
  rw [Quarter.B, a.k_fourth, a.k_second, h.G_formula, a.k_first, Pi.zero_apply]
  ring

theorem end_speed : Tendsto (fun s => -Quarter.G a.k s) atTop (𝓝 a.w) := by
  rw [h.G_formula]
  simpa only [neg_neg] using h.limits.2.2.2.neg

#print axioms G_formula
#print axioms left_boundary
#print axioms stationary
#print axioms end_speed

end Matching.Front
end LengthGrowth.RotatingFront
