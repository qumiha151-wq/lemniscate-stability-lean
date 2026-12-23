import Migration.Carrier.WaveFlow.AllTimeOrders
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-! # Two reflections and the carrier of even wave count -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Pulse

section
open WaveFlow WaveFlow.Slow
namespace Fold
variable {q x : ℝ}

/-- Fold an arbitrary angle into the first quadrant. -/
def angle (q : ℝ) := arcsin |sin q|
def side (x : ℝ) : ℝ := if x < 0 then -1 else 1
def orient (q : ℝ) : ℝ := side (sin q) * side (cos q)

theorem side_sq (x : ℝ) : side x ^ 2 = 1 := by unfold side; split <;> norm_num
theorem side_abs (x : ℝ) : side x * x = |x| := by
  unfold side
  split
  · rename_i h; rw [neg_one_mul,abs_of_neg h]
  · rename_i h; rw [one_mul,abs_of_nonneg (le_of_not_gt h)]

theorem orient_sq (q : ℝ) : orient q ^ 2 = 1 := by
  rw [orient,mul_pow,side_sq,side_sq,one_mul]

theorem angle_cont : Continuous angle := Real.continuous_arcsin.comp continuous_sin.abs

theorem angle_range (q : ℝ) : angle q ∈ Icc 0 (π/2) :=
  ⟨arcsin_nonneg.mpr (abs_nonneg _),arcsin_le_pi_div_two _⟩

theorem angle_eq (a : q ∈ Icc 0 (π/2)) : angle q = q := by
  have h := sin_nonneg_of_nonneg_of_le_pi a.1 (a.2.trans (by linarith [Real.pi_pos]))
  rw [angle,abs_of_nonneg h,arcsin_sin (by linarith [a.1,Real.pi_pos]) a.2]

theorem sin_angle (q : ℝ) : sin (angle q) = |sin q| :=
  sin_arcsin (by linarith [abs_nonneg (sin q)]) (abs_sin_le_one _)

theorem cos_angle (q : ℝ) : cos (angle q) = |cos q| := by
  rw [angle,cos_arcsin,sq_abs,←cos_sq',sqrt_sq_eq_abs]

theorem even (q : ℝ) : angle (-q) = angle q := by simp [angle]
theorem mirror (q : ℝ) : angle (π-q) = angle q := by simp [angle]
theorem shift (q : ℝ) : angle (q+π) = angle q := by simp [angle]

theorem regular (h : angle q ∈ Ioo 0 (π/2)) : sin q≠0 ∧ cos q≠0 := by
  have a := sin_pos_of_pos_of_lt_pi h.1 (h.2.trans (by linarith [Real.pi_pos]))
  have b := cos_pos_of_mem_Ioo (show angle q ∈ Ioo (-(π/2)) (π/2) from
    ⟨by linarith [h.1,Real.pi_pos],h.2⟩)
  rw [sin_angle] at a
  rw [cos_angle] at b
  exact ⟨abs_pos.mp a,abs_pos.mp b⟩

theorem side_locally {f : ℝ → ℝ} (a : ContinuousAt f q) (b : f q ≠ 0) :
    ∀ᶠ y in 𝓝 q, side (f y) = side (f q) := by
  rcases b.lt_or_gt with h|h
  · filter_upwards [a.eventually (gt_mem_nhds h)] with y hy
    simp only [side,if_pos h,if_pos hy]
  · filter_upwards [a.eventually (lt_mem_nhds h)] with y hy
    simp only [side,if_neg h.not_gt,if_neg (not_lt.mpr (le_of_lt hy))]

theorem orient_locally (h : angle q ∈ Ioo 0 (π/2)) :
    ∀ᶠ y in 𝓝 q, orient y = orient q := by
  obtain ⟨i,j⟩ := regular h
  filter_upwards [side_locally continuous_sin.continuousAt i,
    side_locally continuous_cos.continuousAt j] with y m n
  rw [orient,m,n,orient]

end Fold

end

/-! ## Orientation, angular differentiation and the exact carrier after reflection -/

section
open WaveFlow WaveFlow.Slow
namespace Fold
variable {q x : ℝ}

theorem abs_sin_ne (a : angle q ∈ Ioo 0 (π/2)) : |sin q| ≠ -1 ∧ |sin q| ≠ 1 :=
  ⟨by linarith [abs_nonneg (sin q)],(arcsin_lt_pi_div_two.mp a.2).ne⟩

theorem sine_pull (a : angle q ∈ Ioo 0 (π/2)) :
    (fun y => |sin y|) =ᶠ[𝓝 q] (fun y => side (sin q) * sin y) := by
  filter_upwards [side_locally continuous_sin.continuousAt (regular a).1] with y e
  exact (side_abs (sin y)).symm.trans (by rw [e])

theorem smooth (a : angle q ∈ Ioo 0 (π/2)) : ContDiffAt ℝ ∞ angle q := by
  have p : ContDiffAt ℝ ∞ (fun y => |sin y|) q :=
    (contDiffAt_const.mul contDiff_sin.contDiffAt).congr_of_eventuallyEq (sine_pull a)
  exact (contDiffAt_arcsin (abs_sin_ne a).1 (abs_sin_ne a).2).comp q p

theorem derivative (a : angle q ∈ Ioo 0 (π/2)) :
    HasDerivAt angle (orient q) q := by
  have i := abs_sin_ne a
  have p := ((hasDerivAt_sin q).const_mul (side (sin q))).congr_of_eventuallyEq (sine_pull a)
  apply ((hasDerivAt_arcsin i.1 i.2).comp q p).congr_deriv
  rw [sq_abs,←cos_sq',sqrt_sq_eq_abs,orient,div_mul_eq_mul_div]
  have e := abs_pos.mpr (regular a).2
  apply (div_eq_iff e.ne').mpr
  rw [←side_abs (cos q)]
  linear_combination -(side (sin q)*cos q) * side_sq (cos q)

theorem turn_ratio (a : angle q ∈ Ioo 0 (π/2)) :
    cos q * orient q / sin q = cos (angle q) / sin (angle q) := by
  rw [sin_angle,cos_angle,←side_abs (sin q),←side_abs (cos q),orient]
  have b := (regular a).1
  have i : side (sin q)≠0 := by
    intro h
    have u := side_sq (sin q)
    simp [h] at u
  apply (div_eq_div_iff b (mul_ne_zero i b)).mpr
  linear_combination cos q * side (cos q) * sin q * side_sq (sin q)

theorem cosine_nat (m : ℕ) {x y : ℝ} (e : cos x = cos y) :
    cos (m*x) = cos (m*y) := by
  obtain ⟨k,a⟩ := cos_eq_cos_iff.mp e
  apply cos_eq_cos_iff.mpr
  refine ⟨m*k,?_⟩
  rcases a with rfl|rfl
  · left; push_cast; ring
  · right; push_cast; ring

theorem even_carrier {n : ℕ} (e : Even n) (q : ℝ) :
    cos (n*angle q) = cos (n*q) := by
  have h : cos (2*angle q) = cos (2*q) := by
    rw [cos_two_mul,cos_two_mul,cos_angle,sq_abs]
  obtain ⟨m,rfl⟩ := e
  push_cast
  simpa only [show (m:ℝ)+m = m*2 by ring,mul_assoc] using cosine_nat m h

theorem pulse {n : ℕ} (e : Even n) (q : ℝ) :
    initialShape (n*angle q) = initialShape (n*q) := by
  rw [initialShape,initialShape,cos_two_mul,cos_two_mul,even_carrier e]

end Fold

end

end Pulse

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Pulse.Fold.regular
#print axioms MigrationGeometry.Carrier.Pulse.Fold.orient_locally
#print axioms MigrationGeometry.Carrier.Pulse.Fold.derivative
#print axioms MigrationGeometry.Carrier.Pulse.Fold.turn_ratio
#print axioms MigrationGeometry.Carrier.Pulse.Fold.pulse
