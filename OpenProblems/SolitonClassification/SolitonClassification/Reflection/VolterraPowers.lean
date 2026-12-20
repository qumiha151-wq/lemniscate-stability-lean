import SolitonClassification.Reflection.NeumannSeries

/-! # The Volterra estimate is uniform on all finite and infinite fibers -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Volterra (A : Path E →L[ℝ] Path E) (M : ℝ) : Prop :=
  ∀ (f : Path E) (p : Domain), ‖A f p‖ ≤
    ∫ s in (0:ℝ)..(p.2:ℝ), M*‖slice f p.1 s‖

theorem Volterra.iterate {A : Path E →L[ℝ] Path E} {M : ℝ}
    (h : Volterra A M) (i : 0≤M) (f : Path E) (k : ℕ) (p : Domain) :
    ‖(A^k) f p‖≤(M^k/k.factorial*‖f‖)*(p.2:ℝ)^k := by
  induction k generalizing p with
  | zero => simpa using f.norm_coe_le_norm p
  | succ k ih =>
    rw [pow_succ',mul_apply_eq_comp]
    apply (h _ _).trans
    let B := M*(M^k/k.factorial*‖f‖)
    have j (s : ℝ) (m : s∈Icc (0:ℝ) p.2) :
        M*‖slice ((A^k) f) p.1 s‖≤B*s^k := by
      let t : Interval := ⟨s,m.1,m.2.trans p.2.2.2⟩
      have e : clip s=t := clip_val t
      rw [slice,e,show B=M*(M^k/k.factorial*‖f‖) from rfl,mul_assoc]
      exact mul_le_mul_of_nonneg_left (ih (p.1,t)) i
    apply le_trans (intervalIntegral.integral_mono_on (g:=fun s => B*s^k) p.2.2.1
      ((continuous_const.mul (slice_c _ _).norm).intervalIntegrable _ _)
      ((continuous_const.mul (continuous_id'.pow k)).intervalIntegrable _ _) j)
    rw [intervalIntegral.integral_const_mul,integral_pow,zero_pow (Nat.succ_ne_zero k),
      sub_zero,Nat.factorial_succ,pow_succ]
    unfold B
    push_cast
    exact le_of_eq (by simp only [div_eq_mul_inv,mul_inv];ring)

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Volterra.iterate
