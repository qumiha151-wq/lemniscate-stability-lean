import Migration.VariationShift
import Migration.AngularMomentData
import Migration.RestartFieldDifferential

noncomputable section
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel

/-- Spatial differentiation in the weighted coefficient norm. -/
theorem shiftData_deriv {d e : Data}
    (coef : ∀ n : ℤ, e n = (Complex.I * (n:ℂ)) * d n) (a : ℝ) :
    HasDerivAt (fun b : ℝ => shiftData b d) (shiftData a e) a := by
  let F := fun (x : Data) (n : ℤ) (b : ℝ) =>
    (lp.single 1 n (shiftData b x n) : Data)
  have series (x : Data) (b : ℝ) : HasSum (fun n => F x n b) (shiftData b x) :=
    lp.hasSum_single (by norm_num : (1:ENNReal) ≠ ⊤) (shiftData b x)
  have dF (n : ℤ) (b : ℝ) : HasDerivAt (F d n) (F e n b) b := by
    let L := lp.singleContinuousLinearMap ℝ (fun _ : ℤ => ℂ) 1 n
    have h : HasDerivAt (fun z => Field.wave n z * d n) (shiftData b e n) b := by
      apply ((Field.wave_hasDerivAt n b).mul_const (d n)).congr_deriv
      rw [shiftData_apply, coef]
      ring
    exact (L.hasFDerivAt.comp_hasDerivAt b h)
  have es : Summable (fun n : ℤ => ‖e n‖) := by
    simpa using (lp.memℓp e).summable (by norm_num : 0 < (1:ENNReal).toReal)
  have bound (n : ℤ) (b : ℝ) : ‖F e n b‖ ≤ ‖e n‖ := by
    dsimp only [F]
    rw [lp.norm_single (by norm_num : 0 < (1:ENNReal)), shiftData_apply, norm_mul,
      Field.norm_wave, one_mul]
  have h := hasDerivAt_tsum (g := F d) (g' := F e) es dF bound
    (y₀ := (0:ℝ)) (series d 0).summable a
  rw [(series e a).tsum_eq, show (fun b => ∑' n, F d n b) = (fun b => shiftData b d) from
    funext fun b => (series d b).tsum_eq] at h
  exact h

private theorem next_moments {d : Data}
    (mom : ∀ j : ℕ, Summable (fun n => Weighted.weight j n * ‖d n‖)) :
    ∃ e : Data, (∀ n : ℤ, e n = (Complex.I * (n:ℂ)) * d n) ∧
      ∀ j : ℕ, Summable (fun n => Weighted.weight j n * ‖e n‖) := by
  let g := fun n : ℤ => (Complex.I * (n:ℂ)) * d n
  have m (j : ℕ) : Summable (fun n => Weighted.weight j n * ‖g n‖) := by
    apply Summable.of_nonneg_of_le (fun n => mul_nonneg (Weighted.weight_nonneg ..) (norm_nonneg _))
      _ (mom (j+1))
    intro n
    simp only [g, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast,
      Weighted.weight, pow_succ, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity))
      (norm_nonneg _)
  have mg : Memℓp g 1 := by
    apply memℓp_gen
    simpa only [ENNReal.toReal_one, Real.rpow_one, Weighted.weight, pow_zero, one_mul] using m 0
  exact ⟨⟨g, mg⟩, fun _ => rfl, m⟩

/-- All polynomial moments suffice for smooth spatial translation in Data. -/
theorem shiftData_smooth {d : Data}
    (mom : ∀ j : ℕ, Summable (fun n => Weighted.weight j n * ‖d n‖)) :
    ContDiff ℝ ∞ (fun a : ℝ => shiftData a d) := by
  apply contDiff_infty.mpr
  intro n
  induction n generalizing d with
  | zero =>
    obtain ⟨_, he, _⟩ := next_moments mom
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun a =>
      (shiftData_deriv he a).continuousAt)
  | succ n ih =>
    obtain ⟨e, he, hm⟩ := next_moments mom
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun a => (shiftData_deriv he a).differentiableAt, by simp, ?_⟩
    rw [show deriv (fun a => shiftData a d) = (fun a => shiftData a e) from
      funext fun a => (shiftData_deriv he a).deriv]
    exact ih hm

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.shiftData_smooth

