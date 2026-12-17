import SolitonClassification.Contact.Identity

/-! Rational bounds on six inputs, curvature jets and the closing row. -/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace ClosedSimilarity.ShapeMoments.Contact
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

section

namespace Explicit

namespace Estimate
variable {x y X Y : ℝ}

theorem ba (u : |x|≤X) (v : |y|≤Y) : |x+y|≤X+Y :=
  (abs_add_le x y).trans (add_le_add u v)
theorem bs (u : |x|≤X) (v : |y|≤Y) : |x-y|≤X+Y :=
  (abs_sub x y).trans (add_le_add u v)
theorem bn (u : |x|≤X) : |-x|≤X := by rw [abs_neg];exact u
theorem bm (u : |x|≤X) (v : |y|≤Y) : |x*y|≤X*Y := by
  rw [abs_mul]
  exact mul_le_mul u v (abs_nonneg _) ((abs_nonneg _).trans u)
theorem bp {i : ℕ} (u : |x|≤X) : |x^i|≤X^i := by
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) u i
theorem bc (u : 0≤x) : |x|≤x := (abs_of_nonneg u).le

end Estimate

structure Small (z : Data) : Prop where
  k : |z.k| ≤ 1/6
  v : |z.v| ≤ 1/36
  r : |z.r| ≤ 2/216
  j : |z.j| ≤ 4/1296
  u : |z.u| ≤ 1/216
  a : |z.a| ≤ 1/1296

open Estimate
variable {z : Data}

set_option maxHeartbeats 3600000
theorem Small.jet (e : Small z) (i : ℕ) (p : i≤8) : |z.jet i|≤1/6 := by
  obtain ⟨hk,hv,hr,hj,hu,ha⟩ := e
  interval_cases i <;> simp only [Data.jet]
  all_goals
    apply le_trans
    · repeat' first
        | exact hk | exact hv | exact hr | exact hj | exact hu | exact ha
        | apply bs | apply ba | apply bm | apply bp | apply bn
        | exact bc (by norm_num)
    · norm_num

end Explicit

end

section

namespace Explicit

open Estimate
variable {z : Data}

set_option maxHeartbeats 2450000
theorem Small.weights (e : Small z) :
    |z.weight 0| ≤ 1/64 ∧ |z.weight 1| ≤ 1/64 ∧ |z.weight 2| ≤ 1/16 ∧
    |z.weight 3| ≤ 1/8 ∧ |z.weight 4| ≤ 1/4 ∧ |z.weight 5| ≤ 1/4 ∧ |z.weight 6| ≤ 1/8 := by
  obtain ⟨hk,hv,hr,hj,hu,ha⟩ := e
  simp only [Data.weight]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  all_goals
    apply le_trans
    · repeat' first
        | exact hk | exact hv | exact hr | exact hj | exact hu | exact ha
        | apply bs | apply ba | apply bm | apply bp | apply bn
        | exact bc (by norm_num)
    · norm_num

theorem Small.linear (e : Small z) {x : ℕ → ℝ} {M : ℝ} (m : 0≤M)
    (w : ∀ i<7, |x i| ≤ M) : |z.linear x| ≤ M := by
  obtain ⟨p,q,r,s,t,u,v⟩ := e.weights
  unfold Data.linear
  apply le_trans (ba (ba (ba (ba (ba (ba
    (bm p (w 0 (by decide))) (bm q (w 1 (by decide)))) (bm r (w 2 (by decide))))
    (bm s (w 3 (by decide)))) (bm t (w 4 (by decide)))) (bm u (w 5 (by decide))))
    (bm v (w 6 (by decide))))
  linarith only [m]

end Explicit

end

end ClosedSimilarity.ShapeMoments.Contact
