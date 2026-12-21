import LengthGrowth.TwoEnds.NeumannExpansion

/-! # Recovering the exact curvature including its spatial mean -/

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

namespace Synthesis

theorem restore {c : ℕ → ℝ} (hu : Continuous u) (hc : Summable (fun i => |c i|))
    (he : ∀ i, cosMode (nu i) u = c i) :
    EqOn (fun z => cosMode 0 u + expansion c z) u (Icc 0 1) := by
  have h := expansion_cont hc
  apply uniqueness (continuous_const.add h) hu
  intro i
  cases i with
  | zero =>
    have hi := read_mem h 1
    have hj : Integrable (expansion c) (endMeasure 1) := hi.integrable (by norm_num)
    simp only [Pi.add_apply,cosMode,harm,Nat.cast_zero,zero_mul,Real.cos_zero,mul_one]
    rw [integral_add (integrable_const _) hj,expansion_mean hc,add_zero,
      ← intervalIntegral.integral_of_le zero_le_one]
    simp
  | succ i =>
    have j : harm (i+1) = nu i := by simp [harm,nu]
    rw [j,he,cosMode]
    have f : Continuous (fun z => cos (nu i*z)) := by fun_prop
    have r := read_mem f 1
    simp only [Pi.add_apply,add_mul]
    rw [integral_add (f := fun z => cosMode 0 u * cos (nu i*z))
      (g := fun z => expansion c z * cos (nu i*z))
      ((r.integrable (by norm_num)).const_mul _) ((read_mem h 1).integrable_mul r),
      integral_const_mul,cos_zero_integral (zero_lt_one.trans_le (nu_ge i)).ne' (nu_sin i),
      mul_zero,zero_add]
    exact expansion_pair hc i

theorem recover {a T : ℝ} {n : ℕ} {B : ℕ → ℝ} {M : Data} (k : M.Regular)
    (h : Bound a T n M.coefficients B) : Strip a T n false false M.V := by
  have m := Strip.constant a T n (k.mode M 0)
  apply (m.add (h.strip false)).congr
  intro t ht z hz
  have j := h.absolute ht
  have he : series false M.coefficients t z = expansion (M.coefficients t) z :=
    (group_hasSum (expansion_summable j z)).tsum_eq
  rw [Pi.add_apply,Pi.add_apply,he]
  exact restore (k.curvature.uncurry_left t) j (fun _ => rfl) hz

end Synthesis
end Neumann
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Neumann.Synthesis.recover
