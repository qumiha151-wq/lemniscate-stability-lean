import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # Global phase coordinate for a stationary elastica without singular endpoint integrals -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

def gear (u : ℝ) := √(1+(sin u)^2)

theorem gear_sq (u : ℝ) : gear u ^2 = 1+(sin u)^2 :=
  Real.sq_sqrt (by positivity)

theorem gear_pos (u : ℝ) : 0 < gear u := by unfold gear; positivity

theorem gear_bound (u : ℝ) : gear u ≤ 2 := by
  apply Real.sqrt_le_iff.mpr
  exact ⟨by norm_num,by nlinarith [sin_sq_add_cos_sq u,sq_nonneg (cos u)]⟩

theorem gear_d (u : ℝ) :
    HasDerivAt gear (sin u*cos u/gear u) u := by
  apply ((((hasDerivAt_sin u).pow 2).const_add 1).sqrt (by simp only [Pi.pow_apply]; positivity)).congr_deriv
  simp only [gear,Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSubDiff,pow_one]
  field_simp

def tick (u : ℝ) := (gear u)⁻¹

theorem tick_cont : Continuous tick := by
  have c : Continuous gear := continuous_iff_continuousAt.mpr fun u => (gear_d u).continuousAt
  exact c.inv₀ fun u => (gear_pos u).ne'

theorem tick_period : Function.Periodic tick π := by
  intro u
  simp [tick,gear,sin_add_pi]

def clock (x : ℝ) := ∫ u in (0:ℝ)..x, tick u

@[simp] theorem clock_zero : clock 0 = 0 := intervalIntegral.integral_same

theorem clock_d (x : ℝ) : HasDerivAt clock (tick x) x :=
  intervalIntegral.integral_hasDerivAt_right (tick_cont.intervalIntegrable 0 x)
    (tick_cont.stronglyMeasurableAtFilter _ _) tick_cont.continuousAt

theorem clock_step (u : ℝ) : clock (u+π) = clock u + clock π := by
  unfold clock
  rw [← intervalIntegral.integral_add_adjacent_intervals (tick_cont.intervalIntegrable 0 u)
    (tick_cont.intervalIntegrable u (u+π)),tick_period.intervalIntegral_add_eq _ 0,zero_add]

theorem clock_mono : StrictMono clock := by
  apply strictMono_of_deriv_pos
  intro x
  rw [(clock_d x).deriv]
  exact inv_pos.mpr (gear_pos _)

theorem clock_onto : Function.Surjective clock := by
  have u (x) : HasDerivAt (fun t => clock t - t/2) (tick x-1/2) x :=
    (clock_d x).sub ((hasDerivAt_id' x).div_const 2)
  have m := monotone_of_deriv_nonneg (fun x => (u x).differentiableAt)
    (fun x => by rw [(u x).deriv,sub_nonneg,one_div,tick]
                 exact inv_anti₀ (gear_pos x) (gear_bound x))
  intro s
  suffices j : s ∈ clock '' Icc (-2*|s|) (2*|s|) by
    obtain ⟨x,_,e⟩ := j
    exact ⟨x,e⟩
  refine intermediate_value_Icc (show -2*|s| ≤ 2*|s| by linarith [abs_nonneg s])
    (continuous_iff_continuousAt.mpr (fun x => (clock_d x).continuousAt)).continuousOn ?_
  have p := m (show -2*|s| ≤ 0 by linarith [abs_nonneg s])
  have q := m (show 0 ≤ 2*|s| by positivity)
  dsimp only at p q
  rw [clock_zero] at p q
  exact ⟨by linarith [neg_abs_le s],by linarith [le_abs_self s]⟩

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.gear_d
#print axioms MigrationGeometry.Carrier.clock_onto
