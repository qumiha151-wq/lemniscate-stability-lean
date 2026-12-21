import LengthGrowth.TwoEnds.SignedEnergy

/-! # A normalized maximizer on the single arc realizes the physical maximum after relabelling -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 420000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows
open Join Quarter Cut Closing
open Real
open LengthGrowth.Inflections
namespace Motion

variable {a : Profile} {R m l w A B C η s t : ℝ} {n : ℤ}
variable {u v : ℝ → ℝ} {d : LowJet}

variable {L : ℝ → ℝ}

variable {x y : Sources}

namespace Neumann


namespace Data
variable (M : Data) {ξ : ℝ}

variable {a T : ℝ} {n : ℕ}

variable {z : ℝ}

variable {j : ℤ} {u σ : ℝ}

variable {Z : ℝ → ℝ → ℝ}

theorem Transported.bijective (h : M.Transported j Z) (t : ℝ) :
    Function.Bijective (pureZ Z t) :=
  h.trace.bijective (h.toSolution.field_space M 1) (by norm_num : (0:ℝ) < 4)
    M.field_period (loopClock t - 1)

theorem Transported.peak_arc (h : M.Transported j Z) (t : ℝ) :
    (∃ y, |M.mkappa Z t y| = peak (M.mkappa Z t)) ∧
    ∃ z ∈ Icc (0:ℝ) 1,
      loopScale t * peak (M.mkappa Z t) = |M.V (loopClock t) z| ∧
      ∀ u ∈ Icc (0:ℝ) 1, |M.V (loopClock t) u| ≤ |M.V (loopClock t) z| := by
  let τ := loopClock t
  have c := h.curvature.uncurry_left τ
  obtain ⟨z,i,k⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one)
    c.abs.continuousOn
  have p := loopScale_pos t
  have e (y : ℝ) : |M.mkappa Z t y| = (loopScale t)⁻¹ * |M.K τ (pureZ Z t y)| := by
    rw [mkappa,relabel,physicalK,abs_mul,abs_of_pos (inv_pos.mpr p)]
  have v : IsGreatest (range (fun y => |M.mkappa Z t y|)) ((loopScale t)⁻¹ * |M.V τ z|) := by
    constructor
    · obtain ⟨y,b⟩ := (h.bijective M t).2 (2*z)
      refine ⟨y,?_⟩
      dsimp only
      rw [e,b,K,twin,mul_div_cancel_left₀ _ (two_ne_zero' ℝ),arcFold_eq _ _ i]
    rintro _ ⟨y,rfl⟩
    dsimp only
    rw [e]
    obtain ⟨u,σ,b⟩ := cell (pureZ Z t y)
    rw [K,b.even]
    exact mul_le_mul_of_nonneg_left (k b.mem) (inv_pos.mpr p).le
  unfold peak
  rw [v.csSup_eq,mul_inv_cancel_left₀ p.ne']
  exact ⟨v.1,z,i,rfl,fun _ hu => k hu⟩

end Data
end Neumann
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Neumann.Data.Transported.peak_arc
