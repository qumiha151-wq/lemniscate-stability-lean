import PenalizedMigration.BasinChange

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.RestartDuhamel.Charge.Basin
open PhysicalModes AngularReality AngleRecovery Parametric GeometricRate
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

variable {γ : ℝ → ℂ} {r δ : ℝ} {f : ℝ → ℝ} {b : ℂ}

def FreeBall (b : ℂ) (r : ℝ) (f : ℝ → ℝ) (δ : ℝ) : Prop :=
  ∀ y R g, Nearby b r f δ y R g → Migrates y 0

def PenaltyBall (b : ℂ) (r : ℝ) (f : ℝ → ℝ) (δ : ℝ) : Prop :=
  ∀ L : ℝ, 0 ≤ L → ∃ c₀ : ℝ, 0 < c₀ ∧
    ∀ y R g, Nearby b r f δ y R g →
      ∀ c lam : ℝ, 0 < c → c < c₀ → |lam| ≤ L → Migrates (fun x => (c:ℂ)*y x) lam

theorem Uniform.free (p : Uniform b r f δ) (pos : 0 < δ) : FreeBall b r f δ := by
  intro y R g data
  simpa only [Complex.ofReal_one,one_mul] using
    p y R g data 1 0 one_pos (by simpa using pos)

/-- One scale cutoff works for the whole shape ball and every penalty
in a bounded interval, including its endpoints. -/
theorem Uniform.penalties (p : Uniform b r f δ) (pos : 0 < δ) :
    PenaltyBall b r f δ := by
  intro L hL
  let cap := fun c : ℝ => L*(c*(r+δ))^2
  have cc : Continuous cap := by unfold cap; fun_prop
  have e : ∀ᶠ c in 𝓝 (0:ℝ), cap c < δ :=
    cc.continuousAt.eventually (Iio_mem_nhds (by simpa [cap] using pos))
  obtain ⟨c₀,hc₀,bound⟩ := Metric.mem_nhds_iff.mp e
  refine ⟨c₀,hc₀,?_⟩
  intro y R g data c lam hc hc' h
  have atc : cap c < δ := bound (show c ∈ Metric.ball (0:ℝ) c₀ from by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hc]
    exact hc')
  have hR : 0 < R := data.1.1
  have rle : R ≤ r+δ := by linarith [(abs_lt.mp data.2.2.1).2]
  apply p y R g data c lam hc
  rw [abs_mul,abs_of_nonneg (sq_nonneg (c*R))]
  apply lt_of_le_of_lt _ atc
  unfold cap
  exact mul_le_mul h (pow_le_pow_left₀ (mul_pos hc hR).le
    (mul_le_mul_of_nonneg_left rle hc.le) 2) (sq_nonneg _) hL

end MigrationGeometry.RestartDuhamel.Charge.Basin
#print axioms MigrationGeometry.RestartDuhamel.Charge.Basin.Uniform.free
#print axioms MigrationGeometry.RestartDuhamel.Charge.Basin.Uniform.penalties
