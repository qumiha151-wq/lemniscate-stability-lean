import LengthGrowth.ActualFlow.EndLeading
import LengthGrowth.ActualFlow.EndScale
import LengthGrowth.ActualFlow.EndRoot

/-! The next coefficient is controlled by the total variation of the
length correction. It depends Lipschitz continuously on the input path. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Quarter Matching

open FreeElasticScalar

def lengthIntercept (ω B : ℝ) := 4 * (fourthRoot 2 * (B + ω * (Real.log 2/2)))

theorem length_two_terms {ℓ : ℝ → ℝ} {ω B : ℝ}
    (h : Tendsto (fun τ => ℓ τ - ω*τ) atTop (𝓝 B)) :
    Tendsto (fun t => lengthModel ℓ t / fourthRoot t - 2*ω*fourthRoot 2*Real.log t)
      atTop (𝓝 (lengthIntercept ω B)) := by
  have hk := (h.comp clock_top).add (arc_clock_offset.const_mul ω)
  have hj := ((arc_root_limit.mul hk).const_mul 4).add (arc_root_error.const_mul (2*ω))
  rw [mul_zero,add_zero] at hj
  refine hj.congr fun t => ?_
  simp only [Function.comp_apply,lengthModel]
  ring

variable {a : Profile} {R D η P Q : ℝ} {u v w z : ℝ → ℝ → ℝ}

theorem EndPath.two_terms (h : EndPath a R η P u v) (H : EndReady a R D)
    (hη : 0 < η) (hP : 0 ≤ P) (hp : Real.sqrt R * P ≤ endRadius D a.w η) :
    Tendsto (fun t => predictedLength a R u t / fourthRoot t - 2*a.w*fourthRoot 2*Real.log t)
      atTop (𝓝 (lengthIntercept a.w (lengthConstant a R u))) :=
  length_two_terms (h.limit H hη hP hp).1

theorem EndPath.intercept_lip (h : EndPath a R η P u v) (j : EndPath a R η Q w z)
    (H : EndReady a R D) (hη : 0 < η) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hp : Real.sqrt R * P ≤ endRadius D a.w η) (hq : Real.sqrt R * Q ≤ endRadius D a.w η)
    {E : ℝ} (he : 0 ≤ E)
    (hd : ∀ᵐ t ∂half, endNorm (lengthAt R a.w t) (u t-w t) +
      endNorm (lengthAt R a.w t) (v t-z t) ≤ E * Real.exp (-η*t)) :
    |lengthIntercept a.w (lengthConstant a R u) - lengthIntercept a.w (lengthConstant a R w)| ≤
      4 * fourthRoot 2 * (2*D * (endCost a.w η * Real.sqrt R * E)) := by
  have hi : Integrable (selectedRate a R u) half :=
    ((h.select H hη hP hp).velocity H (h.data H hη hP hp)).1
  have hj : Integrable (selectedRate a R w) half :=
    ((j.select H hη hQ hq).velocity H (j.data H hη hQ hq)).1
  have h₀ : 0 ≤ 4 * fourthRoot 2 := by unfold fourthRoot; positivity
  rw [lengthIntercept,lengthIntercept,← mul_sub,← mul_sub,add_sub_add_right_eq_sub,
    ← mul_assoc,lengthConstant,lengthConstant,add_sub_add_left_eq_sub,← integral_sub hi hj,
    abs_mul,abs_of_nonneg h₀]
  exact mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs.trans
    (h.lipschitz j H hη hP hQ hp hq he hd).1) h₀


end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.length_two_terms
#print axioms LengthGrowth.RotatingFront.Rows.Join.EndPath.two_terms
#print axioms LengthGrowth.RotatingFront.Rows.Join.EndPath.intercept_lip
