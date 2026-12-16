import SolitonClassification.MomentScaleBound

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments.Shooting
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

variable {k v U W A : ℝ}

theorem factors (d : 1≤A) (p : |k|≤A) (r : |v|≤A) (q : |U|≤A)
    (s : |W|≤A^3+slopeCap A*A) :
    |1-k^4/2-3*v^2|≤12*A^4 ∧ |2-5/2*k^4+k*W-3*v^2|≤12*A^4 ∧
      |U|≤12*A^3 ∧ |U-11*k*v|≤12*A^3 ∧ |5/2*k^2|≤3*A^2 := by
  have t := zero_lt_one.trans_le d
  have a : A≤A^2 := by nlinarith
  have b : A^2≤A^3 := by nlinarith [mul_le_mul_of_nonneg_right d (sq_nonneg A)]
  have c : A^3≤A^4 := by nlinarith [mul_le_mul_of_nonneg_right d (pow_pos t 3).le]
  have e : k^2≤A^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) p 2
  have f := pow_le_pow_left₀ (sq_nonneg k) e 2
  have g : v^2≤A^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) r 2
  have j : |k*v|≤A^2 := by
    rw [abs_mul,sq]
    exact mul_le_mul p r (abs_nonneg _) t.le
  have l : |k*W|≤3*A^4 := by
    rw [abs_mul]
    apply (mul_le_mul p s (abs_nonneg _) t.le).trans
    unfold slopeCap
    linarith only [c]
  have o : 0≤k^4 := by positivity
  have i := sq_nonneg v
  obtain ⟨u,w⟩ := abs_le.mp q
  obtain ⟨y,z⟩ := abs_le.mp l
  obtain ⟨m,n⟩ := abs_le.mp j
  refine ⟨?_,?_,?_,?_,?_⟩ <;> rw [abs_le] <;> constructor <;>
    linarith only [a,b,c,d,e,f,g,o,i,u,w,y,z,m,n,sq_nonneg k]

end ClosedSimilarity.ShapeMoments.Shooting
#print axioms ClosedSimilarity.ShapeMoments.Shooting.factors
