import SolitonClassification.Ray.LineTracking

/-! # Subquadratic physical stress along the full outgoing arc -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray
namespace Shot

variable (x : Shot)

theorem stress_bound (s : ℝ) :
    ‖x.S s‖ ≤ x.k s ^ 2 / 2 + |x.v s| := by
  rw [S,norm_mul,norm_T,mul_one]
  apply (norm_add_le _ _).trans
  simp [norm_pow]

theorem jet_stress {r : ℝ} (p : 0 < r) (z : (x.jet r).Within) :
    ‖x.S (r^3)‖ ≤ 2*r^2 := by
  have v : (x.jet r).E ≤ 1 := (x.jet r).EW.trans
    ((show (x.jet r).W ≤ _ from z).trans (by norm_num))
  have a := (x.jet r).parts.1.trans v
  have b := (x.jet r).parts.2.1.trans v
  have h : x.k (r^3)^2 ≤ r^2 := by
    simpa only [Shot.jet,div_pow,div_le_iff₀ (by positivity : 0 < r^2),one_mul] using a
  have j : |x.v (r^3)| ≤ r^2 := by
    have u := sq_le_sq.mp (show (x.jet r).b^2 ≤ 1^2 from by simpa using b)
    simpa only [Shot.jet,abs_div,abs_of_nonneg (sq_nonneg r),abs_one,
      div_le_iff₀ (by positivity : 0 < r^2),one_mul] using u
  exact (x.stress_bound _).trans (by linarith only [h,j,sq_nonneg r])

end Shot
namespace Bench

variable {L a m q : ℝ} (b : Bench L a m q)
include b

theorem stress {x : Shot} {R : ℝ} (n : Near x (L^3) m) (z : Strip x L R q) :
    ∀ t ∈ Icc 0 (R^3), ‖x.S t‖ ≤ 2*R^2 := by
  have p : 1 ≤ L := by linarith [b.base]
  intro t i
  rcases le_total t (L^3) with h | h
  · have j : t ∈ Icc 0 (L^3) := ⟨i.1,h⟩
    have a := pow_le_pow_left₀ (abs_nonneg _) ((n.k t j).trans b.launch.small) 2
    rw [sq_abs] at a
    have r : 1 ≤ R^2 := one_le_pow₀ (p.trans z.order)
    exact (x.stress_bound t).trans (by linarith only [r,a,n.v t j,b.launch.small])
  · obtain ⟨r,j,rfl⟩ := cube_cover z.order (show t ∈ Icc (L^3) (R^3) from ⟨h,i.2⟩)
    have u := zero_lt_one.trans_le (p.trans j.1)
    exact (x.jet_stress u (z.within r j)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ u.le j.2 2) (by norm_num))

end Bench

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Shot.jet_stress
#print axioms ClosedSimilarity.Limits.Ray.Bench.stress
