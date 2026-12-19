import SolitonClassification.Limits.EulerTerms

/-! # Exact diagonal multiplier for every order, including its two exceptional uses -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Exponential
open Branch

namespace Frame
variable (d : Frame)

def index (n j k : ℕ) : ℝ := (2/3:ℝ)*(n-1+j+k:ℝ)

theorem mean_act (n j k : ℕ) :
    frozen (d.act d.drift n 0 j k 1 0)= index n j k • d.atom 1 j k 1 := by
  have v : d.atom 0 j k 0=0 := by simp [atom]
  simp only [act,drift,v,mul_zero,add_zero,Nat.cast_zero,zero_smul,map_add,map_smul,
    d.term_w,d.term_j,d.term_k,index]
  rw [smul_smul,smul_smul,smul_smul,←add_smul,←add_smul]
  congr 1
  ring

theorem mean_start : frozen (d.act d.drift 0 0 0 1 1 0)=0 := by
  rw [d.mean_act];norm_num [index]

theorem spin_start : d.act d.spin 0 0 0 1 1 0=U := by
  simp [act,spin,atom]

theorem log_term : frozen d.W=(2/3:ℝ) • d.atom 1 0 0 1 := by
  rw [d.mean_W];simp [atom]

theorem half_index {n j k : ℕ} (h : 1≤n) (s : 2≤n+j+k) :
    ((n:ℝ)+1)/6 ≤ index n j k := by
  have i : (1:ℝ)≤n := by exact_mod_cast h
  have t : (2:ℝ)≤n+j+k := by exact_mod_cast s
  unfold index
  linarith

end Frame

end Exponential

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Exponential.Frame.mean_act
#print axioms ClosedSimilarity.Limits.Exponential.Frame.mean_start
#print axioms ClosedSimilarity.Limits.Exponential.Frame.spin_start
#print axioms ClosedSimilarity.Limits.Exponential.Frame.log_term
#print axioms ClosedSimilarity.Limits.Exponential.Frame.half_index
