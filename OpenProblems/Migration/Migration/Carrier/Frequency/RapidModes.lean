import Migration.Carrier.Frequency.TwistedDerivative

/-! # Smooth cell coefficients have all absolute polynomial moments -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Frequency
variable {ξ μ : ℝ} {n l : ℤ} {f g h : ℝ → ℂ}

theorem cyclic_deriv (p : Cyclic f) (d : Differentiable ℝ f) :
    Cyclic (deriv f) :=
  cyclic_zero.mp ((cyclic_zero.mpr p).derivative fun x => (d x).hasDerivAt)

theorem weight_step (p : Cyclic f) (a : ∀ x, HasDerivAt f (g x) x) (c : Continuous g)
    (n : ℤ) : wt n * ‖cf 0 f n‖ = ‖cf 0 f n‖ + ‖cf 0 g n‖ := by
  rw [cf_deriv (cyclic_zero.mpr p) a c,norm_mul,norm_mul,symbol_norm,Complex.norm_I,
    mul_one,freq,add_zero,wt,add_mul,one_mul]

theorem mode_decay (p : Cyclic f) (d : ContDiff ℝ ∞ f) (k : ℕ) :
    ∃ C : ℝ, ∀ n, wt n ^ k * ‖cf 0 f n‖ ≤ C := by
  induction k generalizing f with
  | zero =>
    obtain ⟨C,a⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Icc 0 (2*π)) d.continuous.continuousOn
    exact ⟨C, fun n => by simpa only [pow_zero,one_mul] using cf_bound a 0 n⟩
  | succ k ih =>
    obtain ⟨L,a⟩ := ih p d
    obtain ⟨u,v⟩ := contDiff_infty_iff_deriv.mp d
    obtain ⟨R,b⟩ := ih (cyclic_deriv p u) v
    refine ⟨L+R,fun n => ?_⟩
    rw [pow_succ,mul_assoc,weight_step p (fun x => (u x).hasDerivAt) v.continuous,mul_add]
    exact add_le_add (a _) (b _)

theorem moment_of_decay {z : ℤ → ℂ} {C : ℝ} {k : ℕ}
    (d : ∀ n, wt n ^ (k+2) * ‖z n‖ ≤ C) :
    Summable (fun n => wt n ^ k * ‖z n‖) := by
  apply (kernel_sum.mul_left C).of_nonneg_of_le
  · exact fun n => mul_nonneg (pow_nonneg (wt_pos _).le _) (norm_nonneg _)
  intro n
  rw [kernel,← div_eq_mul_one_div,le_div_iff₀ (sq_pos_of_pos (wt_pos _)),mul_right_comm,
    ← pow_add]
  exact d n

theorem smooth_fast (p : Cyclic f) (d : ContDiff ℝ ∞ f) : Fast (cf 0 f) := by
  refine ⟨fun _ => norm_nonneg _,fun k => ?_⟩
  obtain ⟨C,h⟩ := mode_decay p d (k+2)
  exact moment_of_decay h

theorem Fast.summable_norm {z : ℤ → ℂ} (h : Fast z) : Summable fun n => ‖z n‖ := by
  simpa using h.summable 0

end Frequency

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Frequency.mode_decay
#print axioms MigrationGeometry.Carrier.Frequency.moment_of_decay
#print axioms MigrationGeometry.Carrier.Frequency.smooth_fast
