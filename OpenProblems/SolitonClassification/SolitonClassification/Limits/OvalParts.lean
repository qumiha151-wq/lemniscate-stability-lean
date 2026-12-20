import SolitonClassification.Limits.FastOval

/-! # Differentiate and integrate by parts in the physical phase clock -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

namespace Diff
variable {f g a b : Wave}

theorem mul (x : Diff f a) (y : Diff g b) : Diff (f*g) (a*g+f*b) := by
  intro t
  change HasDerivAt (fun s => atPhase f s*atPhase g s)
    (√2*(atPhase a t*atPhase g t+atPhase f t*atPhase b t)) t
  apply ((x t).mul (y t)).congr_deriv;ring

theorem power (x : Diff f a) (n : ℕ) :
    Diff (f^n) ((n:ℝ) • (f^(n-1)*a)) := by
  intro t
  change HasDerivAt (fun s => atPhase f s^n) (√2*(n*(atPhase f t^(n-1)*atPhase a t))) t
  apply ((x t).pow n).congr_deriv;ring

theorem mean (x : Diff f a) : avg a=0 := by
  apply avg_derivative (g:=fun t => atPhase f t/√2)
    (fun t => by dsimp only;rw [at_p f t])
  intro t
  rw [sub_zero]
  apply ((x t).div_const _).congr_deriv
  exact mul_div_cancel_left₀ _ (by positivity)

theorem parts (x : Diff f a) (y : Diff g b) :
    avg (f*b)= -avg (a*g) := by
  have e := (x.mul y).mean
  rw [map_add] at e
  linarith

end Diff

theorem u_d : Diff u G := by
  intro t
  change HasDerivAt (fun s => atPhase mW s^2) (√2*(√2*atPhase mW t*atPhase vW t)) t
  simp only [at_m,at_v]
  apply (((M_d _).comp t ((hasDerivAt_id' t).add_const crest)).pow 2).congr_deriv
  norm_num
  linear_combination -M (t+crest)*V (t+crest)*Real.sq_sqrt (by norm_num : (0:ℝ)≤2)

theorem G_d : Diff G (1-(3:ℝ) • u^2) := by
  have e : vW*vW+U*(-(U*u))=1-(3:ℝ) • u^2 := by
    apply wave_ext
    intro t
    change atPhase vW t*atPhase vW t+atPhase U t* -(atPhase U t*atPhase u t)=1-3*atPhase u t^2
    linear_combination oval_wave t - atPhase u t*U_sq t
  rw [←e];exact U_d.mul v_d

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Diff.mean
#print axioms ClosedSimilarity.Limits.Selected.Diff.parts
#print axioms ClosedSimilarity.Limits.Selected.u_d
#print axioms ClosedSimilarity.Limits.Selected.G_d
