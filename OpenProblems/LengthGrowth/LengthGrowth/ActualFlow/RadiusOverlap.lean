import LengthGrowth.ActualFlow.AveragingRadius

/-! Spatial comparison for the positive averaging kernel on the arclength lift. -/

noncomputable section
open Set MeasureTheory Filter
namespace LengthGrowth.AveragedEnergy

theorem kernel_compare (u v : ℝ) :
    kernel u ≤ (1+‖v-u‖) ^ (20:ℝ) * kernel v := by
  have base : (1:ℝ)+‖v‖ ≤ (1+‖v-u‖) * (1+‖u‖) := by
    have h := norm_add_le (v-u) u
    rw [sub_add_cancel] at h
    nlinarith only [h,mul_nonneg (norm_nonneg (v-u)) (norm_nonneg u)]
  have p := Real.rpow_le_rpow (by positivity) base (show (0:ℝ) ≤ 20 by norm_num)
  rw [Real.mul_rpow (by positivity) (by positivity)] at p
  unfold kernel
  rw [Real.rpow_neg (by positivity),Real.rpow_neg (by positivity),← div_eq_mul_inv,
    le_div_iff₀ (by positivity), inv_mul_eq_div,div_le_iff₀ (by positivity)]
  exact p

variable (c : ClosedFrenetCurve)

private def density (x r y : ℝ) : ℝ :=
  kernel ((x-y)/r) * (c.curvature y ^ 2 / 2)

private theorem density_integrable (x : ℝ) :
    Integrable (density c x (radius c x)) := by
  obtain ⟨hp,one⟩ := radius_spec c x
  rw [localMass_integral c x hp] at one
  change radius c x * (∫ y, density c x (radius c x) y) = 1 at one
  by_contra hn
  rw [integral_undef hn,mul_zero] at one
  exact zero_ne_one one

theorem mass_near_radius (x y : ℝ) :
    localMass c x (radius c y) ≤ (1+‖(x-y)/radius c y‖) ^ (20:ℝ) := by
  let r := radius c y
  let K := (1+‖(x-y)/r‖) ^ (20:ℝ)
  have bound (u : ℝ) : density c x r u ≤ K * density c y r u := by
    have h := kernel_compare ((x-u)/r) ((y-u)/r)
    rw [show (y-u)/r - (x-u)/r = -((x-y)/r) by ring, norm_neg] at h
    exact (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ c.curvature u ^ 2 / 2)).trans_eq
      (mul_assoc ..)
  have h := integral_mono_of_nonneg (μ := volume) (f := density c x r)
    (Eventually.of_forall (fun _ => mul_nonneg (kernel_nonneg _) (by positivity)))
    ((density_integrable c y).const_mul K) (Eventually.of_forall bound)
  rw [integral_const_mul] at h
  have hp := (radius_spec c y).1
  have one := (radius_spec c y).2
  rw [localMass_integral c y hp] at one
  rw [localMass_integral c x hp]
  refine (mul_le_mul_of_nonneg_left h hp.le).trans_eq ?_
  change r * (K * ∫ u, density c y r u) = K
  rw [mul_left_comm]
  exact (congrArg (K * ·) one).trans (mul_one K)

def overlapFactor := (2:ℝ) ^ (20:ℝ)

theorem overlapFactor_one : 1 ≤ overlapFactor :=
  Real.one_le_rpow (by norm_num) (by norm_num)

theorem radius_compare (x y : ℝ) (near : ‖x-y‖ ≤ radius c y) :
    radius c y ≤ overlapFactor * radius c x := by
  have xp := (radius_spec c x).1
  have yp := (radius_spec c y).1
  rcases le_total (radius c y) (radius c x) with le|le
  · exact le.trans (le_mul_of_one_le_left xp.le overlapFactor_one)
  apply (div_le_iff₀ xp).mp
  refine (localMass_large c x le).trans ((mass_near_radius c x y).trans ?_)
  have z : ‖(x-y)/radius c y‖ ≤ 1 := by
    rw [norm_div, Real.norm_of_nonneg yp.le]
    exact (div_le_one yp).mpr near
  exact Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)

def triangle (y h : ℝ) : ℝ :=
  max 0 (radius c y - h) * (c.curvature y ^ 2 / 2)

def overlapCost : ℝ := overlapFactor / kernel overlapFactor

theorem overlapCost_pos : 0 < overlapCost := by
  unfold overlapCost kernel
  exact div_pos (one_pos.trans_le overlapFactor_one) (by positivity)

private def envelope (x h : ℝ) : ℝ :=
  overlapCost * (radius c x * density c x (radius c x) (x-h))

private theorem envelope_nonneg (x h : ℝ) : 0 ≤ envelope c x h :=
  mul_nonneg overlapCost_pos.le (mul_nonneg (radius_spec c x).1.le
    (mul_nonneg (kernel_nonneg _) (by positivity)))

private theorem triangle_le (x h : ℝ) (hh : 0 ≤ h) :
    triangle c (x-h) h ≤ envelope c x h := by
  have xp := (radius_spec c x).1
  rcases le_total (radius c (x-h)) h with le|le
  · rw [triangle,max_eq_left (sub_nonpos.mpr le),zero_mul]
    exact envelope_nonneg c x h
  have near := radius_compare c x (x-h) (by rwa [sub_sub_cancel,Real.norm_of_nonneg hh])
  have b : ‖h / radius c x‖ ≤ overlapFactor := by
    rw [Real.norm_of_nonneg (div_nonneg hh xp.le)]
    exact (div_le_iff₀ xp).mpr (le.trans near)
  have k : kernel overlapFactor ≤ kernel (h / radius c x) := by
    unfold kernel
    rw [Real.norm_of_nonneg (one_pos.trans_le overlapFactor_one).le]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
  have q : overlapFactor ≤ overlapCost * kernel (h/radius c x) := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left k overlapCost_pos.le)
    exact (div_mul_cancel₀ _ (by unfold kernel; positivity)).symm
  have tc : max 0 (radius c (x-h) - h) ≤ overlapFactor * radius c x :=
    max_le ((radius_spec c (x-h)).1.le.trans near) ((sub_le_self _ hh).trans near)
  unfold triangle envelope density
  rw [sub_sub_cancel]
  exact (mul_le_mul_of_nonneg_right
    (tc.trans (mul_le_mul_of_nonneg_right q xp.le)) (by positivity)).trans_eq (by ring)

theorem triangle_integral_le (x : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    (∫ h in 0..R, triangle c (x-h) h) ≤ overlapCost := by
  have mass : (∫ h, envelope c x h) = overlapCost := by
    let g := density c x (radius c x)
    have h := Measure.integral_comp_mul_left (fun t => g (x+t)) (-1)
    rw [integral_add_left_eq_self] at h
    simp only [neg_one_mul, ← sub_eq_add_neg, show |(-1:ℝ)⁻¹| = 1 by norm_num,one_smul] at h
    unfold envelope
    rw [integral_const_mul,integral_const_mul,h]
    obtain ⟨hp,one⟩ := radius_spec c x
    rw [localMass_integral c x hp] at one
    exact (congrArg (overlapCost * ·) one).trans (mul_one overlapCost)
  have env : Integrable (envelope c x) := by
    by_contra hn
    exact overlapCost_pos.ne ((integral_undef hn).symm.trans mass)
  have cont : Continuous (fun h => triangle c (x-h) h) :=
    (continuous_const.max (((radius_continuous c).comp
      (continuous_const.sub continuous_id)).sub continuous_id)).mul
        (((c.curvature_continuous.comp (continuous_const.sub continuous_id)).pow 2).div_const 2)
  refine (intervalIntegral.integral_mono_on (μ := volume) hR
    (cont.intervalIntegrable _ _) env.intervalIntegrable (fun h hh => triangle_le c x h hh.1)).trans ?_
  rw [intervalIntegral.integral_of_le hR]
  exact (setIntegral_le_integral env (Eventually.of_forall (envelope_nonneg c x))).trans_eq mass

end LengthGrowth.AveragedEnergy
#print axioms LengthGrowth.AveragedEnergy.triangle_integral_le
