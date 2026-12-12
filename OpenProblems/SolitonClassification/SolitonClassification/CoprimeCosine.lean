import SolitonClassification.InnerLimit

namespace ClosedSimilarity.SlowStress

/-- At a primitive rotation, every nonconstant mode of the cyclic
second difference has a positive eigenvalue, at most four. -/
theorem coprime_cosine (m n j : ℕ) (cop : m.Coprime n) (hj : 0 < j) (hj' : j < n) :
    0 < 2 - 2 * Real.cos (2 * Real.pi * m * j / n) ∧
    2 - 2 * Real.cos (2 * Real.pi * m * j / n) ≤ 4 := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast hj.trans hj'
  have hπ : 0 < 2 * Real.pi := by positivity
  constructor
  · have hne : Real.cos (2 * Real.pi * m * j / n) ≠ 1 := by
      intro eq
      obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).mp eq
      have hmul : (m : ℝ) * j = n * (k : ℝ) := by
        apply mul_left_cancel₀ hπ.ne'
        calc
          _ = 2 * Real.pi * m * j := by ring
          _ = k * (2 * Real.pi) * n := ((eq_div_iff hn.ne').mp hk).symm
          _ = _ := by ring
      have hd : n ∣ m * j := by
        apply Int.natCast_dvd_natCast.mp
        refine ⟨k, ?_⟩
        exact_mod_cast hmul
      exact (not_le.mpr hj') (Nat.le_of_dvd hj (cop.symm.dvd_of_dvd_mul_left hd))
    linarith only [lt_of_le_of_ne (Real.cos_le_one _) hne]
  · linarith only [Real.neg_one_le_cos (2 * Real.pi * m * j / n)]

end ClosedSimilarity.SlowStress

#print axioms ClosedSimilarity.SlowStress.coprime_cosine
