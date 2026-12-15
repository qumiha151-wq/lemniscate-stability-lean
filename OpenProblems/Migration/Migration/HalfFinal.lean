import Migration.HalfAmplitude
import Migration.HalfProfile

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
open PhysicalModes GeometricRate Flow ProjectedAngle Evolution HeightWeight HeatBudget
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {P : ℕ → Panel} {k : ℕ → ℝ} {u : ℕ → ℝ → ℝ → ℝ}
  {i j : ℕ} {a s : ℝ}

/-- All inputs to the instantaneous comparison, except the tangential
choice of origin. These are properties of one fixed orbit and its
physical launch variation. -/
structure JacobiBounds (Y : ℝ → ℂ) (Z : ℝ → ℝ) (K R M h : ℝ) : Prop where
  curve : Profile Y K R
  rms : (∫ x in (0:ℝ)..period, Z x ^ 2) ≤ period*M^2
  value : ∀ x, |Z x| ≤ 2*M/h
  second : ∀ x, |R^2 * scalarArcJet Y Z 2 x| ≤ 2*M/h^5

theorem effective_pos {r t : ℝ} (rp : 0 < r) (tp : 0 < t) : 0 < effective r t :=
  lt_min (by positivity) (span_pos rp)

theorem Plan.jacobi_bounds (p : Plan P k) (d : Wide P k u) (data : UniformData P k u)
    (hi : i ≤ j) (hj : j ≤ 453) (hs : s ∈ Icc 0 (P i).S)
    (ha : a ∈ Ioo 0 (P j).S) (strict : AllSlices P (Guarded P (Interior P k u)) j a)
    (age : (P i).t s < (P j).t a) :
    let t := (P j).t a - (P i).t s
    let Z := response (P j).run.B (deriv (P j).t a) a t
    ∃ R, JacobiBounds ((P j).orbit a t) Z (k i) R (2/5 * amplitude P k i j a)
      (eighth (effective (k i) t)) := by
  let D := P j
  let t := D.t a - (P i).t s
  let Z := response D.run.B (deriv D.t a) a t
  let M := 2/5 * amplitude P k i j a
  have tp : 0 < t := sub_pos.mpr age
  have kp := zero_lt_one.trans_le (d.scales.roots i (hi.trans hj)).1
  have hp := eighth_pos (effective_pos kp tp)
  obtain ⟨R,hR⟩ := p.profile_at d hi hj hs (Ioo_subset_Icc_self ha) strict.extract.2 strict.weak age
  have point := p.response_point d data hi hj hs ha strict age
  dsimp only at point
  refine ⟨R,hR,?_,fun x => (le_div_iff₀ hp).mpr (point x).1,?_⟩
  · have top := p.energy_paid d data hi hj hs ha strict t ⟨tp.le,le_rfl⟩
    have un : ∀ x, speed ((D.run.B a).position t) x = R := hR.speed_eq
    rw [Evolution.mass] at top
    change (∫ x in (0:ℝ)..period, Z x^2 * speed ((D.run.B a).position t) x) ≤
      period * 7 * M^2 at top
    simp only [un,intervalIntegral.integral_mul_const] at top
    have low : 0 < R := lt_of_lt_of_le (by norm_num) hR.size
    apply le_of_mul_le_mul_right _ low
    apply top.trans
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hR.size period_pos.le) (sq_nonneg M)).trans_eq (by ring)
  · intro x
    have sm := (D.run.B a).position_slice_smooth (show t ∈ Ioi (0:ℝ) from tp)
    have reg := (D.run.B a).immersion t tp
    have sz : ContDiff ℝ ∞ Z :=
      (response_regular D.run.flows.toEvolution a (deriv D.t a) tp).1
    have jet : iteratedDeriv 2 Z x = R^2 * scalarArcJet (D.orbit a t) Z 2 x := by
      rw [← angular_iterated]
      exact congrFun (angularJet_uniform sm reg sz hR.speed_eq 2) x
    rw [← jet]
    exact (le_div_iff₀ (pow_pos hp 5)).mpr (point x).2

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.effective_pos
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.Plan.jacobi_bounds
