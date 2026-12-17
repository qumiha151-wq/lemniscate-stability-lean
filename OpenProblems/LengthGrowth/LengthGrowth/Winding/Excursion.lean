import LengthGrowth.Winding.InitialBend
import Mathlib.Analysis.InnerProductSpace.Calculus

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Winding
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

open LengthGrowth.RotatingFront
variable {a : Profile}

def trialChord (x : ℝ) :=
  x - (51/40)^2/2 * (x^5/5 - 2*(3/4)^2*x^3/3 + (3/4)^4*x)

theorem trialChord_d (x : ℝ) : HasDerivAt trialChord
    (1 - (51/40 * (x^2-(3/4)^2))^2/2) x := by
  have d := hasDerivAt_id' x
  have e := (((d.pow 5).div_const 5).sub
    (((d.pow 3).const_mul (2*(3/4)^2)).div_const 3)).add (d.const_mul ((3/4)^4))
  apply (d.sub (e.const_mul ((51/40)^2/2))).congr_deriv
  ring

theorem model_place (a : Profile) (s : ℝ) : a.place s = body a s * a.direction s :=
  rfl

/-- A genuine macroscopic excursion outside the limiting circle, proved
by projecting on the tangent at one interior point of the arc. -/
theorem excursion (ha : Matching.Front a) : 41/40 < ‖body a (5/4)‖ := by
  let d := a.direction (3/4)
  let q (s : ℝ) := inner ℝ (a.place s) d
  have hd : ‖d‖ = 1 := a.direction_norm _
  have hq (s : ℝ) : HasDerivAt q (inner ℝ (a.direction s) d) s := by
    apply ((a.place_deriv s).inner ℝ (hasDerivAt_const s d)).congr_deriv
    simp
  have h : q 0 - trialChord 0 ≤ q (5/4) - trialChord (5/4) := by
    apply increasing (by norm_num : (0:ℝ) ≤ 5/4)
      (f := fun s => q s - trialChord s)
      (d := fun s => inner ℝ (a.direction s) d - (1 - (51/40 * (s^2-(3/4)^2))^2/2))
      (fun s _ => (hq s).sub (trialChord_d s))
    intro s hs
    have p := direction_change ha hs (show (3/4:ℝ) ∈ Icc (0:ℝ) (5/4)
      by constructor <;> norm_num)
    change ‖a.direction s - d‖^2 ≤ _ at p
    rw [norm_sub_sq_real,hd,a.direction_norm] at p
    linarith only [p]
  have b : q (5/4) ≤ ‖body a (5/4)‖ := by
    apply (le_abs_self _).trans
    apply (abs_real_inner_le_norm (a.place _) d).trans
    rw [hd,mul_one,model_place,norm_mul,a.direction_norm,mul_one]
  have u : q 0 = 0 := by simp [q,a.place_zero ha]
  unfold trialChord at h
  linarith only [h,u,b]

end LengthGrowth.Winding
#print axioms LengthGrowth.Winding.trialChord_d
#print axioms LengthGrowth.Winding.excursion
