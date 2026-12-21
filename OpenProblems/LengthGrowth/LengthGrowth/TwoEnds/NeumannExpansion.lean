import LengthGrowth.TwoEnds.CosineUniqueness

/-! # Mean zero cosine series and recovery of all positive coefficients -/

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
def expansion (c : ℕ → ℝ) (z : ℝ) := ∑' i, 2*c i * Real.cos (nu i*z)

variable {c : ℕ → ℝ}

private theorem term_bound {b : ℝ} (hb : |b| ≤ 1) (a : ℝ) :
    ‖2*a*b‖ ≤ 2*|a| := by
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact mul_le_of_le_one_right (by positivity) hb

theorem expansion_summable (hc : Summable (fun i => |c i|)) (z : ℝ) :
    Summable (fun i => 2*c i * Real.cos (nu i*z)) :=
  Summable.of_norm_bounded (hc.mul_left 2) (fun _ => term_bound (Real.abs_cos_le_one _) _)

theorem expansion_cont (hc : Summable (fun i => |c i|)) :
    Continuous (expansion c) :=
  continuous_tsum (f := fun i z => 2*c i * Real.cos (nu i*z))
    (by intro; fun_prop) (hc.mul_left 2) (fun _ _ => term_bound (Real.abs_cos_le_one _) _)

theorem expansion_pair (hc : Summable (fun i => |c i|)) (j : ℕ) :
    modePair (expansion c) (fun z => Real.cos (nu j*z)) = c j := by
  let F := fun (i : ℕ) (z : ℝ) => 2*c i * Real.cos (nu i*z) * Real.cos (nu j*z)
  have hs : HasSum (fun i => ∫ z, F i z ∂endMeasure 1)
      (modePair (expansion c) (fun z => Real.cos (nu j*z))) := by
    apply MeasureTheory.hasSum_integral_of_dominated_convergence (F := F) (μ := endMeasure 1)
      (f := fun z => expansion c z * Real.cos (nu j*z))
      (fun i _ => 2 * |c i|)
    · exact fun i => (show Continuous (F i) by unfold F; fun_prop).aestronglyMeasurable
    · intro i
      filter_upwards with z
      unfold F
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (show ‖Real.cos (nu j*z)‖ ≤ 1 by
        rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)).trans
          (term_bound (Real.abs_cos_le_one _) _)
    · exact Eventually.of_forall fun _ => hc.mul_left 2
    · exact integrable_const _
    · exact Eventually.of_forall fun z =>
        (expansion_summable hc z).hasSum.mul_right (Real.cos (nu j*z))
  have he (i : ℕ) : (∫ z, F i z ∂endMeasure 1) = if i = j then c j else 0 := by
    have hi := (orthogonal (zero_lt_one.trans_le (nu_ge i))
      (zero_lt_one.trans_le (nu_ge j)) (nu_sin i) (nu_sin j)).2
    unfold modePair at hi
    unfold F endMeasure
    simp_rw [mul_assoc (2 * c i)]
    rw [integral_const_mul,hi]
    simp only [nu_injective.eq_iff]
    split_ifs with h
    · rw [h]; ring
    · rw [mul_zero]
  rw [← hs.tsum_eq]
  simp_rw [he]
  simp


theorem expansion_mean (hc : Summable (fun i => |c i|)) :
    (∫ z in Ioc (0:ℝ) 1, expansion c z) = 0 := by
  have h : HasSum (fun i => ∫ z in Ioc (0:ℝ) 1, 2*c i*cos (nu i*z))
      (∫ z in Ioc (0:ℝ) 1, expansion c z) := by
    apply MeasureTheory.hasSum_integral_of_dominated_convergence
      (F := fun i z => 2*c i*cos (nu i*z)) (μ := endMeasure 1)
      (f := expansion c) (fun i _ => 2 * |c i|)
    · intro i
      exact (show Continuous (fun z => 2*c i*cos (nu i*z)) by fun_prop).aestronglyMeasurable
    · exact fun _ => Eventually.of_forall fun _ => term_bound (abs_cos_le_one _) _
    · exact Eventually.of_forall fun _ => hc.mul_left 2
    · exact integrable_const _
    exact Eventually.of_forall fun z => (expansion_summable hc z).hasSum
  have e (i) : (∫ z in Ioc (0:ℝ) 1, 2*c i*cos (nu i*z)) = 0 := by
    rw [integral_const_mul,cos_zero_integral (zero_lt_one.trans_le (nu_ge i)).ne' (nu_sin i),mul_zero]
  rw [← h.tsum_eq]
  simp only [e,tsum_zero]

theorem Bound.absolute {c : ℝ → ℕ → ℝ} {a T : ℝ} {n : ℕ} {B : ℕ → ℝ}
    (h : Bound a T n c B) (ht : t ∈ Icc a T) :
    Summable (fun i => |c t i|) := by
  rw [summable_partition (fun i => abs_nonneg (c t i))
    (s := fun k => (octave (2^k) : Set ℕ)) (fun i => unique_octave i)]
  refine ⟨fun _ => Summable.of_finite,Summable.of_nonneg_of_le
    (fun i => tsum_nonneg (fun _ => abs_nonneg _)) ?_ h.summable⟩
  intro i
  rw [Finset.tsum_subtype' _ (fun j => |c t j|)]
  simpa only [pow_zero,one_mul] using (h.lower (Nat.zero_le n)).shell i t ht

end Synthesis
end Neumann
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Neumann.Synthesis.expansion_mean
#print axioms LengthGrowth.TwoEnds.Motion.Neumann.Synthesis.Bound.absolute
