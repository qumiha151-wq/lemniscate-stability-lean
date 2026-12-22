import Migration.Carrier.LongPeriod.LongBounds

/-! # Uniform bounds for a restricted frozen solution with its genuine physical error -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace LongPeriod
open Frequency Evolution
variable {N r m l q : ℤ} {j k : ℕ}
variable {A B d a b σ : ℝ} {c : ℝ × ℝ → ℝ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {S : Scale a b E}
  (h : Rate c A B d) (g : Clock A B a b σ) (T : Times S)
variable [CompleteSpace E] {f z : ℤ → ℤ → E} {y : ℤ → ℤ → Paths a b}
variable {C D H L : ℝ}

theorem restrict (p : 0 < N) (u : |waveNo N r| ≤ 1)
    (e : Frozen.Equation h g T (waveNo N r) f y z)
    (s : Mixed wt (j+4) wt j f) (t : Mixed wt (j+4) wt j z)
    (w : Mixed wt (j+4) wt j y) (v : Mixed wt (j+4) wt (j+4) (Frozen.pathValue S y))
    (l : mixedNorm wt (j+4) wt j z + mixedNorm wt (j+4) wt (j+4) (Frozen.pathValue S y) ≤ L)
    (b : orderNorm wt j (h.multiplier g) ≤ C) :
    Approx h g T N j (fold N r f) (fold N r y) (fold N r z)
      (2^(j+4)*L) ((N:ℝ)⁻¹ * factor j C * L) := by
  obtain ⟨i,a⟩ := line_equation h g T p u e s t w v
  obtain ⟨c,d,k,q⟩ := line_bounds p u w t v l
  obtain ⟨α,β⟩ := defect_bound h g T p u v b
  have M := (norm_nn (fun i => (wt_pos i).le) _ _).trans b
  have V := mixed_nn (fun i => (wt_pos i).le) (fun i => (wt_pos i).le) (j+4) j z
  have r := mul_nonneg (show (0:ℝ) ≤ (N:ℝ)⁻¹ by positivity) (factor_nn M j)
  refine ⟨i,c,d,k,q,?_,?_⟩
  · rwa [a,add_sub_cancel_left]
  rw [a,add_sub_cancel_left]
  exact β.trans (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left V).trans l) r)

end LongPeriod

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.LongPeriod.restrict
