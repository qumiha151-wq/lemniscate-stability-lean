import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import LengthGrowth.ActualFlow.ForceRateSpatial

noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace LengthGrowth.ActualFlow.LocalConservation

/-- Inverse speed in a graph chart, as a function of its slope. -/
def inverseSpeed (p : ℝ → ℝ) (x : ℝ) : ℝ := (Real.sqrt (1 + p x ^ 2))⁻¹

def arcDerivative (p f : ℝ → ℝ) (x : ℝ) : ℝ := inverseSpeed p x * deriv f x

def graphCurvature (p q : ℝ → ℝ) (x : ℝ) : ℝ := q x * inverseSpeed p x ^ 3

private theorem inverseSpeed_deriv {p : ℝ → ℝ} {q x : ℝ} (hp : HasDerivAt p q x) :
    HasDerivAt (inverseSpeed p) (-p x * q * inverseSpeed p x ^ 3) x := by
  have hs : 0 < 1 + p x ^ 2 := by positivity
  have hb : Real.sqrt (1 + p x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
  apply ((((hp.pow 2).const_add 1).sqrt hs.ne').inv hb).congr_deriv
  dsimp [inverseSpeed]
  field_simp

/-- The normal elastic velocity written in fixed horizontal graph coordinates.
The four slope jets have their ordinary derivative relations everywhere. -/
theorem graph_elastic_velocity (p q r w : ℝ → ℝ)
    (hp : ∀ x, HasDerivAt p (q x) x) (hq : ∀ x, HasDerivAt q (r x) x)
    (hr : ∀ x, HasDerivAt r (w x) x) (x : ℝ) :
    -(arcDerivative p (arcDerivative p (graphCurvature p q)) x +
       graphCurvature p q x ^ 3 / 2) / inverseSpeed p x =
      -inverseSpeed p x ^ 4 * w x +
      10 * p x * inverseSpeed p x ^ 6 * q x * r x +
      (5/2 - 15 * p x ^ 2) * inverseSpeed p x ^ 8 * q x ^ 3 := by
  let v := inverseSpeed p
  have dv (y : ℝ) := inverseSpeed_deriv (hp y)
  have dk (y : ℝ) : HasDerivAt (graphCurvature p q)
      (r y * v y ^ 3 - 3 * p y * q y ^ 2 * v y ^ 5) y := by
    apply ((hq y).mul ((dv y).pow 3)).congr_deriv
    dsimp [v]
    ring
  have formula : arcDerivative p (graphCurvature p q) =
      fun y => r y * v y ^ 4 - 3 * p y * q y ^ 2 * v y ^ 6 := by
    funext y
    unfold arcDerivative
    rw [(dk y).deriv]
    dsimp [v]
    ring
  have dks : HasDerivAt (fun y => r y * v y ^ 4 - 3 * p y * q y ^ 2 * v y ^ 6)
      (w x * v x ^ 4 - 10 * p x * q x * r x * v x ^ 6 -
       3 * q x ^ 3 * v x ^ 6 + 18 * p x ^ 2 * q x ^ 3 * v x ^ 8) x := by
    apply (((hr x).mul ((dv x).pow 4)).sub
      (((((hp x).const_mul 3).mul ((hq x).pow 2))).mul ((dv x).pow 6))).congr_deriv
    dsimp [v]
    ring
  have hpos : 0 < 1 + p x ^ 2 := by positivity
  have hv : v x ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr hpos).ne'
  have hrel : (1 + p x ^ 2) * v x ^ 2 = 1 := by
    dsimp [v, inverseSpeed]
    rw [inv_pow, Real.sq_sqrt hpos.le]
    exact mul_inv_cancel₀ hpos.ne'
  rw [formula]
  unfold arcDerivative
  rw [dks.deriv]
  change -(v x * _ + (q x * v x ^ 3) ^ 3 / 2) / v x = _
  change _ = -v x ^ 4 * w x + 10 * p x * v x ^ 6 * q x * r x +
    (5 / 2 - 15 * p x ^ 2) * v x ^ 8 * q x ^ 3
  apply (div_eq_iff hv).mpr
  linear_combination -3 * q x ^ 3 * v x ^ 7 * hrel

/-- A single continuous weighted curve with nonzero total weight detects every
continuous scalar field under translations and contractions of its image. -/
theorem contracted_curve_detects (q : ℝ × ℝ → ℝ) (Y : ℝ → ℝ × ℝ) (weight : ℝ → ℝ)
    (hq : Continuous q) (hY : Continuous Y) (hf : Continuous weight) (L : ℝ)
    (nonzero : (∫ s in (0 : ℝ)..L, weight s) ≠ 0)
    (tests : ∀ (z : ℝ × ℝ) (ε : ℝ), 0 < ε →
      (∫ s in (0 : ℝ)..L, q (z + ε • Y s) * weight s) = 0) :
    ∀ z, q z = 0 := by
  intro z
  let test := fun ε : ℝ => ∫ s in (0 : ℝ)..L, q (z + ε • Y s) * weight s
  have ct : Continuous test :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (ε : ℝ) (s : ℝ) => q (z + ε • Y s) * weight s)
      (by unfold Function.uncurry; fun_prop) 0 L
  have lim : Tendsto test (𝓝[>] (0 : ℝ)) (𝓝 (test 0)) :=
    ct.continuousAt.continuousWithinAt
  have pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  have allzero : test =ᶠ[𝓝[>] (0 : ℝ)] fun _ => (0 : ℝ) := by
    filter_upwards [pos] with ε he
    exact tests z ε he
  have hz : test 0 = 0 := tendsto_nhds_unique lim (tendsto_const_nhds.congr' allzero.symm)
  simpa [test, intervalIntegral.integral_const_mul, nonzero] using hz

end LengthGrowth.ActualFlow.LocalConservation
#print axioms LengthGrowth.ActualFlow.LocalConservation.graph_elastic_velocity
#print axioms LengthGrowth.ActualFlow.LocalConservation.contracted_curve_detects
