import LengthGrowth.ActualFlow.RadialPhysicalRate

noncomputable section
open MeasureTheory Filter Topology Set
open scoped Interval
open LengthGrowth.ActualFlow
namespace LengthGrowth.RadialWiener

theorem polar_speed_error {r p : ℝ → ℝ} {x : ℝ} (dr : HasDerivAt r (p x) x) :
    |speed (polarPosition r) x - 1| ≤ |r x-1| + |p x| := by
  rw [polar_speed dr]
  let v := Real.sqrt (speedSq (r x) (p x))
  have sq : v^2 = (r x)^2+(p x)^2 := Real.sq_sqrt (by dsimp [speedSq]; positivity)
  have pos : 0 ≤ v := Real.sqrt_nonneg _
  have lo : |r x| ≤ v := by nlinarith [sq_abs (r x),abs_nonneg (r x),sq_nonneg (p x)]
  have hi : v ≤ |r x| + |p x| := by
    nlinarith [sq_abs (r x), sq_abs (p x),mul_nonneg (abs_nonneg (r x)) (abs_nonneg (p x)),
      abs_nonneg (r x),abs_nonneg (p x)]
  change |v-1| ≤ _
  apply abs_le.mpr
  constructor
  · linarith [neg_le_abs (r x-1),le_abs_self (r x),abs_nonneg (p x)]
  · have triangle := abs_add_le (r x-1) 1
    rw [sub_add_cancel,abs_one] at triangle
    linarith

theorem polar_length_error {r p : ℝ → ℝ} {P η : ℝ} (period : 0 ≤ P)
    (dr : ∀ x, HasDerivAt r (p x) x) (cp : Continuous p)
    (small : ∀ x ∈ Icc 0 P, |r x-1| + |p x| ≤ η) :
    |materialLength (polarPosition r) P - P| ≤ P * η := by
  have cr : Continuous r := continuous_iff_continuousAt.mpr (fun x => (dr x).continuousAt)
  have cs : Continuous (speed (polarPosition r)) := by
    rw [show speed (polarPosition r) = (fun x => Real.sqrt (speedSq (r x) (p x))) from funext (fun x => polar_speed (dr x))]
    exact (Continuous.add (cr.pow 2) (cp.pow 2)).sqrt
  have err (x) (hx : x ∈ Icc 0 P) := abs_le.mp ((polar_speed_error (dr x)).trans (small x hx))
  have hi := intervalIntegral.integral_mono_on (μ:=volume) period (cs.intervalIntegrable 0 P)
    (intervalIntegrable_const (b := P) (c := 1+η)) (fun x hx => by linarith [(err x hx).2])
  have lo := intervalIntegral.integral_mono_on (μ:=volume) period
    (intervalIntegrable_const (a := (0:ℝ)) (c := 1-η)) (cs.intervalIntegrable 0 P)
    (fun x hx => by linarith [(err x hx).1])
  rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero] at hi lo
  apply abs_le.mpr
  unfold materialLength
  constructor <;> linarith

/-- Uniform radial slope decay implies the exact physical leading length
constant for the actual material lengths on the expanding spatial scale. -/
theorem physical_length_limit {P K : ℝ} (period : 0 ≤ P)
    (r p : ℝ → ℝ → ℝ) (R η : ℝ → ℝ) (dr : ∀ t x, HasDerivAt (r t) (p t x) x)
    (cp : ∀ t, Continuous (p t)) (radius : ∀ t, 0 < R t)
    (scale : ∀ t, 0 < t → (R t)^4 = K+2*t) (small : ∀ t x, x ∈ Icc 0 P → |r t x-1|+|p t x| ≤ η t)
    (decay : Tendsto η atTop (𝓝 0)) :
    Tendsto (fun t => materialLength (scalePosition (R t) (polarPosition (r t))) P ^ 4 / t)
      atTop (𝓝 (2*P^4)) := by
  let L := fun t => materialLength (polarPosition (r t)) P
  have lim : Tendsto L atTop (𝓝 P) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hη : Tendsto (fun t => P*η t) atTop (𝓝 0) := by simpa using decay.const_mul P
    filter_upwards [hη.eventually_lt_const hε] with t ht
    rw [Real.dist_eq]
    exact (polar_length_error period (dr t) (cp t) (small t)).trans_lt ht
  have inv : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have rad : Tendsto (fun t : ℝ => K*t⁻¹+2) atTop (𝓝 2) := by
    simpa using (inv.const_mul K).add_const 2
  apply (rad.mul (lim.pow 4)).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [scalePosition_materialLength (radius t),mul_pow,scale t ht]
  dsimp [L]
  field_simp

end LengthGrowth.RadialWiener
#print axioms LengthGrowth.RadialWiener.physical_length_limit
