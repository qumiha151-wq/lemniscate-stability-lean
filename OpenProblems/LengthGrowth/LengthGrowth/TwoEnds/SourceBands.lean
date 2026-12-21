import LengthGrowth.TwoEnds.NeumannSources
import LengthGrowth.ActualFlow.ModeImprove

/-! # Uniform band estimates for the two continuous source terms -/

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

theorem power_bound (X Y A B N : ℝ) (n : ℕ) (hn : 1 ≤ N)
    (x : N^(2*n) * X ≤ A) (y : N^(2*n) * Y ≤ B) :
    N^2 * (2 * X + 8 * Y) ≤ (2*A + 8*B)*N^4/(N^(n+1))^2 := by
  have hp := zero_lt_one.trans_le hn
  rw [le_div_iff₀ (by positivity)]
  rw [mul_comm 2 n,pow_mul] at x y
  rw [pow_succ]
  convert mul_le_mul_of_nonneg_right
    (add_le_add (mul_le_mul_of_nonneg_left x (by norm_num : (0:ℝ) ≤ 2))
      (mul_le_mul_of_nonneg_left y (by norm_num : (0:ℝ) ≤ 8))) (pow_nonneg hp.le 4)
    using 1
  ring

def BandsOn (a T : ℝ) (r : ℕ) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc a T, ∀ N : ℝ, 1 ≤ N → ∀ I : Finset ℕ,
    (∀ i ∈ I, N ≤ nu i ∧ nu i ≤ 2*N) →
      bandEnergy I nu (fun i => M.force (nu i)) 0 t ≤ C*N^4/(N^r)^2

theorem Solution.band (h : M.Solution) (ha : 0 ≤ a) (v : Strip a T (n+1) false false M.V) :
    M.BandsOn a T (n+1) := by
  obtain ⟨A,j,k⟩ := Bands.cos_bound (h.stripLower M ha v)
  obtain ⟨B,p,q⟩ := Bands.sin_bound (h.stripUpper M ha v)
  refine ⟨2*A+8*B,by positivity,fun t ht N hn I hi => ?_⟩
  have z : ∀ i ∈ I, N ≤ nu i := fun i v => (hi i v).1
  simp only [bandEnergy,pow_zero,one_mul]
  exact (bound_sum (fun i => cosMode (nu i) (M.lower t))
    (fun i => sinMode (nu i) (M.upper t)) hn I (fun i v => (hi i v).2)).trans
      (power_bound _ _ _ _ N n hn (k t ht N hn I z) (q t ht N hn I z))

theorem Regular.coercive (h : M.Regular) (ht : a ≤ T) :
    ∃ α : ℝ, 0 < α ∧ ∀ t ∈ Icc a T, α ≤ (M.width t)⁻¹ ^ 4 := by
  have hc : Continuous (fun t => (M.width t)⁻¹ ^ 4) :=
    (h.width.inv₀ (fun t => (h.positive t).ne')).pow 4
  obtain ⟨x,_,hx⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ht) hc.continuousOn
  exact ⟨(M.width x)⁻¹ ^ 4,pow_pos (inv_pos.mpr (h.positive x)) _,fun _ ht => hx ht⟩

end Data
end Neumann
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Neumann.Data.Solution.band
