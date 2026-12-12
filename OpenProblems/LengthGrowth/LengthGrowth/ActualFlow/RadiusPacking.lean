import LengthGrowth.ActualFlow.RadiusQuarterLength
import LengthGrowth.ActualFlow.RadiusOverlap
import LengthGrowth.PeriodicWindowGap
import LengthGrowth.ActualFlow.CompactParameterIntegral

/-! A one-sided triangle at every point has mass comparable to the
square of its radius. Periodic translation turns the integral of these
masses into an integral of the bounded overlaps. -/

noncomputable section
open Set MeasureTheory Filter Function
set_option maxHeartbeats 350000
namespace LengthGrowth.AveragedEnergy
open ActualFlow

variable (c : ClosedFrenetCurve)

private theorem triangle_continuous : Continuous (uncurry (triangle c)) :=
  (continuous_const.max (((radius_continuous c).comp continuous_fst).sub continuous_snd)).mul
    (((c.curvature_continuous.comp continuous_fst).pow 2).div_const 2)

private theorem triangle_periodic (h : ℝ) : Periodic (fun x => triangle c x h) c.period := by
  intro x
  simp only [triangle, radius_periodic c x, c.curvature_periodic x]

private theorem translate_integral (h : ℝ) :
    (∫ x in 0..c.period, triangle c (x-h) h) = ∫ x in 0..c.period, triangle c x h := by
  simp only [sub_eq_add_neg]
  rw [intervalIntegral.integral_comp_add_right (f := fun x => triangle c x h)]
  simpa [add_comm] using (triangle_periodic c h).intervalIntegral_add_eq (-h) 0

private theorem swap (f : ℝ → ℝ → ℝ) (cf : Continuous (uncurry f))
    {R P : ℝ} (r : 0 ≤ R) (p : 0 ≤ P) :
    (∫ x in 0..P, ∫ h in 0..R, f x h) = ∫ h in 0..R, ∫ x in 0..P, f x h := by
  have integrable : IntegrableOn (uncurry f) (uIoc 0 P ×ˢ uIoc 0 R) := by
    rw [uIoc_of_le p,uIoc_of_le r]
    exact (cf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  exact intervalIntegral_intervalIntegral_swap integrable

private theorem double_mass {R : ℝ} (r : 0 ≤ R) :
    (∫ x in 0..c.period, ∫ h in 0..R, triangle c x h) ≤ overlapCost * c.period := by
  let f := fun x h => triangle c (x-h) h
  have cf : Continuous (uncurry f) :=
    (continuous_const.max (((radius_continuous c).comp
      (continuous_fst.sub continuous_snd)).sub continuous_snd)).mul
        (((c.curvature_continuous.comp (continuous_fst.sub continuous_snd)).pow 2).div_const 2)
  have eq : (∫ x in 0..c.period, ∫ h in 0..R, f x h) =
      (∫ x in 0..c.period, ∫ h in 0..R, triangle c x h) := by
    rw [swap _ cf r c.period_pos.le,swap _ (triangle_continuous c) r c.period_pos.le]
    simp_rw [f, translate_integral]
  rw [← eq]
  have ci := continuousOn_intervalIntegral_on_closed_slab (F := f)
    (a := 0) (b := R) (c := 0) (d := c.period) cf.continuousOn
  have bound := intervalIntegral.integral_mono_on (μ := volume) c.period_pos.le
    (ci.intervalIntegrable_of_Icc c.period_pos.le) (intervalIntegrable_const (c := overlapCost))
    (fun x _ => triangle_integral_le c x r)
  simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul,mul_comm c.period] using bound

private theorem half_triangle (x : ℝ) {R : ℝ} (cap : radius c x ≤ R) :
    c.curvature x ^ 2 * radius c x ^ 2 / 8 ≤ ∫ h in 0..R, triangle c x h := by
  let r := radius c x
  let e := c.curvature x ^ 2 / 2
  have pos : 0 < r := (radius_spec c x).1
  have cts : Continuous (triangle c x) :=
    (continuous_const.max (continuous_const.sub continuous_id)).mul continuous_const
  have ep : 0 ≤ e := by dsimp [e]; positivity
  have hr : 0 ≤ r/2 := by positivity
  have narrow : r/2 ≤ R := by change r ≤ R at cap; linarith
  have b := intervalIntegral.integral_mono_on (μ := volume) hr
    (intervalIntegrable_const (c := r/2 * e)) (cts.intervalIntegrable 0 (r/2))
    (fun h hh => mul_le_mul_of_nonneg_right
      (show r/2 ≤ max 0 (r-h) from (show r/2 ≤ r-h by linarith [hh.2]).trans (le_max_right ..)) ep)
  have bigger := intervalIntegral.integral_mono_interval (f := triangle c x) (μ := volume)
    le_rfl hr narrow (Eventually.of_forall (fun _ => mul_nonneg (le_max_left ..) ep))
    (cts.intervalIntegrable 0 R)
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at b
  refine le_trans (le_of_eq ?_) (b.trans bigger)
  dsimp [r,e]
  ring

theorem radius_second_moment :
    (∫ x in 0..c.period, c.curvature x ^ 2 * radius c x ^ 2) ≤
      8 * overlapCost * c.period := by
  obtain ⟨y,_,cap⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr c.period_pos.le) (radius_continuous c).continuousOn
  let R := radius c y
  have ci := continuousOn_intervalIntegral_on_closed_slab (F := triangle c)
    (a := 0) (b := R) (c := 0) (d := c.period) (triangle_continuous c).continuousOn
  have ct := ((c.curvature_continuous.pow 2).mul ((radius_continuous c).pow 2)).div_const 8
  have b := intervalIntegral.integral_mono_on (μ := volume) c.period_pos.le
    (ct.intervalIntegrable 0 c.period) (ci.intervalIntegrable_of_Icc c.period_pos.le)
    (fun x hx => half_triangle c x (cap hx))
  have p := b.trans (double_mass c (radius_spec c y).1.le)
  rw [intervalIntegral.integral_div] at p
  simp only [Pi.mul_apply,Pi.pow_apply] at p
  linarith only [p]

theorem radius_first_moment :
    weightedEnergy c (radius c) 1 ^ 2 ≤ 4 * overlapCost * (c.energy * c.period) := by
  have st := interval_integral_mul_sq_le c.curvature_continuous
    (c.curvature_continuous.mul (radius_continuous c)) c.period_pos.le
  have sq (x : ℝ) : c.curvature x * (c.curvature x * radius c x) =
      c.curvature x ^ 2 * radius c x := by ring
  simp only [Pi.mul_apply,mul_pow,sq] at st
  have pos := intervalIntegral.integral_nonneg_of_forall (μ := volume) c.period_pos.le
    (fun x => sq_nonneg (c.curvature x))
  have cap := st.trans (mul_le_mul_of_nonneg_left (radius_second_moment c) pos)
  simp only [weightedEnergy,Real.rpow_one,ClosedFrenetCurve.energy]
  linarith only [cap]

end LengthGrowth.AveragedEnergy

namespace LengthGrowth.ActualFlow.ForwardImmersion
open LengthGrowth.AveragedEnergy

theorem radius_energy_of_bounded_product (c : ForwardImmersion)
    (bound : c.HasBoundedEnergyLength) : c.HasBoundedRadiusEnergy := by
  obtain ⟨K,cap⟩ := bound
  have kp := (mul_pos (c.energy_pos (le_refl 0)) (c.length_pos (le_refl 0))).trans_le (cap 0 le_rfl)
  have op := overlapCost_pos
  refine ⟨Real.sqrt (4*overlapCost*K),by positivity,?_⟩
  intro t ht
  let p := c.regularPositionAt ht
  have b := radius_first_moment p.closedFrenetCurve
  rw [p.closedFrenetCurve_energy,p.closedFrenetCurve_period] at b
  exact Real.le_sqrt_of_sq_le (b.trans (mul_le_mul_of_nonneg_left (cap t ht) (by positivity)))

/-- The radius-weighted bending criterion is equivalent to fourth-root
growth for each individual forward free flow. -/
theorem quarter_length_iff_radius_energy (c : ForwardImmersion) (flow : c.IsNormalFEF) :
    c.HasQuarterLengthBound ↔ c.HasBoundedRadiusEnergy :=
  ⟨fun h => c.radius_energy_of_bounded_product (c.bounded_energyLength_of_quarter_length flow h),
    c.quarter_length_of_radius_energy flow⟩

end LengthGrowth.ActualFlow.ForwardImmersion
#print axioms LengthGrowth.ActualFlow.ForwardImmersion.quarter_length_iff_radius_energy
