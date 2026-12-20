import SolitonClassification.Ray.StraightFlight

/-! # A parameter box arbitrarily close to the straight solution on any fixed interval -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

structure Near (x : Shot) (S m : ℝ) : Prop where
  k : ∀ t ∈ Icc 0 S, |x.k t| ≤ m
  v : ∀ t ∈ Icc 0 S, |x.v t| ≤ m
  F : ∀ t ∈ Icc 0 S, |x.F t| ≤ m
  G : ∀ t ∈ Icc 0 S, |x.G t - t| ≤ m

structure Launch (S a m : ℝ) : Prop where
  base : 1 ≤ S
  pos : 0 < a
  radius : a ≤ 1
  bound : 0 < m
  small : m ≤ 1/2
  cubic : m^3 ≤ a/2000
  box : ∀ c d, |c| ≤ a → |d| ≤ a/1000 → Near (family c d) S m

theorem launches {S ε : ℝ} (p : 1 ≤ S) (e : 0 < ε) :
    ∃ a m, Launch S a m ∧ m < ε := by
  obtain ⟨C,q,h⟩ := flight_estimate (by linarith : 0 ≤ S)
  obtain ⟨a,j,l⟩ := exists_between
    (show 0 < min (min 1 (1/(2000*C^3))) (min ((1/2)/C) (ε/C)) by positivity)
  simp only [lt_min_iff] at l
  have m : C*a ≤ 1/2 := by rw [mul_comm]; exact ((lt_div_iff₀ q).mp l.2.1).le
  refine ⟨a,C*a,⟨p,j,l.1.1.le,by positivity,m,?_,?_⟩,?_⟩
  · have y : a*(2000*C^3)<1 := (lt_div_iff₀ (by positivity)).mp l.1.2
    have b := mul_le_mul_of_nonneg_right y.le (sq_nonneg a)
    nlinarith only [b,mul_le_mul_of_nonneg_left l.1.1.le j.le]
  · intro c d hc hd
    have b (t) (ht : t ∈ Icc 0 S) :=
      (dist_pi_le_iff (by positivity : 0 ≤ C*a)).mp
        (h a l.1.1.le c d hc (by linarith) t ht)
    constructor
    · intro t ht; simpa [family] using b t ht 0
    · intro t ht; simpa [family] using b t ht 1
    · intro t ht; simpa [family] using b t ht 2
    · intro t ht; simpa [family,Real.dist_eq] using b t ht 3
  · rw [mul_comm]; exact (lt_div_iff₀ q).mp l.2.2

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.launches
