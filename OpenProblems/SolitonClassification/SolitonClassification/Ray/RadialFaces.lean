import SolitonClassification.Ray.FluxComparison

/-! # An angle margin uniform over both signs of the initial normal support -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray
namespace Shot

variable (x : Shot)

theorem kick {T d σ : ℝ} (one : σ^2 = 1) (d0 : 0 ≤ d)
    (a : ∀ s ∈ Icc 0 T, d ≤ σ*x.bend s) :
    ∀ s ∈ Icc 0 T, (d*s)^2 ≤ x.v s ^ 2 := by
  intro s hs
  have step := rises (f := fun t => σ * x.v t - d*t) hs.1 (by
    intro t ht
    refine ⟨_,((x.dv t).const_mul σ).sub ((hasDerivAt_id' t).const_mul d),?_⟩
    simpa only [mul_one, sub_nonneg,bend] using a t ⟨ht.1,ht.2.trans hs.2⟩)
  have hi : d*s ≤ σ*x.v s := by simpa [x.v0,sub_nonneg] using step
  simpa only [mul_pow,one,one_mul] using pow_le_pow_left₀ (mul_nonneg d0 hs.1) hi 2

/-- A strict, uniform margin. No linearized solution, uniqueness of the shooting
parameter, or estimates of the normal support on the long interval are needed. -/
theorem angle_face {T M d H σ : ℝ} (one : σ^2 = 1) (d0 : 0 < d) (p : 0 < T) (r : T ≤ M)
    (h : ∀ s ∈ Icc 0 M, |x.k s| ≤ 1/2)
    (a : ∀ s ∈ Icc 0 T, d ≤ σ*x.bend s) (c : σ*x.bend 0 ≤ H)
    (small : x.k M*x.v M < d^2*T^3/12) :
    σ*x.θ M < -(d^2*T^3/12) / H := by
  have w := x.angle_work p.le r h (x.kick one d0.le a)
  have lo := d0.trans_le (a 0 (left_mem_Icc.mpr p.le))
  have b : σ*x.θ M*(σ*x.bend 0) < -(d^2*T^3/12) := by
    rw [mul_mul_mul_comm,← sq,one,one_mul]
    linarith only [w,small]
  have n : σ*x.θ M < 0 := by
    by_contra! nn
    exact (not_lt_of_ge (le_trans (neg_nonpos.mpr (by positivity)) (mul_nonneg nn lo.le))) b
  exact (lt_div_iff₀ (lo.trans_le c)).mpr ((mul_le_mul_of_nonpos_left c n.le).trans_lt b)

end Shot

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Shot.kick
#print axioms ClosedSimilarity.Limits.Ray.Shot.angle_face
