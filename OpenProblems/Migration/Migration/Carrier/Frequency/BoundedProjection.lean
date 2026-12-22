import Migration.Carrier.Frequency.ZeroMask

/-! # The periodic spectral projection is bounded and idempotent on every weighted coefficient space -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Frequency
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {k : ℕ} {f : ℝ → ℂ}

def project0 (B : JacobiBasis 0) (y : ℤ → E) :=
  synth 0 B.F (mask B.μ (analyze 0 B.F y))

theorem project0_cf (B : JacobiBasis 0) (q : Cyclic f) (c : Continuous f) :
    project0 B (cf 0 f) = cf 0 (removeC f) := by
  rw [project0,← periodic_mask B c]
  exact B.reconstruct_cf (cyclic_zero.mpr (removeC_cyclic q)) (removeC_cont c)

theorem cost_positive (k : ℕ) : 0 < cellCost jacU jacV k := by
  have h := (major_rapid jacU_smooth.fast jacV_smooth.fast).factor_pos k
  have d : 0 < ∑' n, kernel n :=
    kernel_sum.tsum_pos kernel_nn 0 (by simp [kernel,wt])
  exact mul_pos h (mul_pos (by norm_num) d)

theorem project0_bound (B : JacobiBasis 0) {y : ℤ → E} (s : OrderSum wt k y) :
    OrderSum wt k (project0 B y) ∧
    orderNorm wt k (project0 B y) ≤ 2*cellCost jacU jacV k ^ 2 * orderNorm wt k y := by
  obtain ⟨a,v⟩ := (B.system.analysis (by simp) s).2
  obtain ⟨m,l⟩ := mask_bound (μ := B.μ) (fun i => (eig_pos (B.μ i)).le) a
  obtain ⟨t,p⟩ := (B.system.synthesis (by simp) m).2
  refine ⟨t,p.trans ?_⟩
  exact (mul_le_mul_of_nonneg_left (l.trans v) (cost_positive k).le).trans_eq (by ring)

theorem project0_analysis (B : JacobiBasis 0) {y : ℤ → E} (s : OrderSum wt k y) :
    analyze 0 B.F (project0 B y) = mask B.μ (analyze 0 B.F y) :=
  B.analyze_synth (by simp) (mask_bound (μ := B.μ) (fun i => (eig_pos (B.μ i)).le)
    (B.system.analysis (by simp) s).2.1).1

theorem project0_twice (B : JacobiBasis 0) {y : ℤ → E} (s : OrderSum wt k y) :
    project0 B (project0 B y) = project0 B y := by
  rw [project0,project0_analysis B s,mask_twice]
  rfl

end Frequency

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Frequency.project0_cf
#print axioms MigrationGeometry.Carrier.Frequency.project0_bound
#print axioms MigrationGeometry.Carrier.Frequency.project0_twice
