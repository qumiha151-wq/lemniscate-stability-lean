import Migration.SlopeCost

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
open PhysicalModes GeometricRate Flow ProjectedAngle Evolution HeightWeight HeatBudget
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {P : ℕ → Panel} {k : ℕ → ℝ} {u : ℕ → ℝ → ℝ → ℝ}
  {i j : ℕ} {a s l b : ℝ}

/-- Integrated contribution of one source interval to one observation,
before the universal spatial loss. -/
def fare (P : ℕ → Panel) (k : ℕ → ℝ) (i j : ℕ) :=
  Real.sqrt ((P j).integralMass / period) * Real.exp (expense P k i j)

theorem fare_nonneg : 0 ≤ fare P k i j := by unfold fare; positivity

theorem amplitude_path (P : ℕ → Panel) (k : ℕ → ℝ) (i j : ℕ) :
    ∃ L : ℝ → ℝ, ContinuousOn L (Icc 0 (P j).S) ∧
      (∀ a ∈ Ioo 0 (P j).S, DifferentiableAt ℝ L a) ∧
      (∀ a ∈ Ioo 0 (P j).S, amplitude P k i j a ≤ deriv L a) ∧
      MonotoneOn L (Icc 0 (P j).S) ∧ L (P j).S - L 0 ≤ fare P k i j := by
  let D := P j
  let u := Real.exp (expense P k i j)
  have pp := period_pos
  have dc := (contDiff_infty_iff_deriv.mp D.st).2.continuous
  obtain ⟨c,n⟩ := raw_continuous D.sf D.sr D.sb D.pf D.hr D.small dc.continuousOn
  have cf : ContinuousOn (fun a => D.loadMass a / period * u^2) (Icc 0 D.S) :=
    (c.div_const _).mul continuousOn_const
  have nf (a : ℝ) (ha : a ∈ Icc 0 D.S) : 0 ≤ D.loadMass a / period * u^2 :=
    mul_nonneg (div_nonneg (n a ha) pp.le) (sq_nonneg _)
  obtain ⟨L,cl,dl,nn,src,tot⟩ := rms_budget D.size (fare_nonneg (P:=P) (k:=k) (i:=i) (j:=j))
    cf nf (by
      rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_div,
        fare,mul_pow,← mul_assoc,← mul_div_assoc]
      have h : (P j).integralMass/period ≤ Real.sqrt ((P j).integralMass/period)^2 := by
        rcases le_total 0 ((P j).integralMass/period) with e|e
        · exact (Real.sq_sqrt e).symm.le
        · exact e.trans (sq_nonneg _)
      exact mul_le_mul_of_nonneg_right h (sq_nonneg _))
  refine ⟨L,cl,dl,?_,?_,tot⟩
  · intro v hv
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (nn v hv)
    unfold amplitude
    rw [mul_pow,Real.sq_sqrt (show 0 ≤ (P j).loadMass v / period from
      div_nonneg (n v (Ioo_subset_Icc_self hv)) pp.le)]
    exact src v hv
  · apply monotoneOn_of_deriv_nonneg (convex_Icc ..) cl
    · rw [interior_Icc]
      exact fun v hv => (dl v hv).differentiableWithinAt
    rwa [interior_Icc]

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.fare_nonneg
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.amplitude_path
