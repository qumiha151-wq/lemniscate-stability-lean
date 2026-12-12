import LengthGrowth.ActualFlow.AveragedEnergyDecay
import LengthGrowth.CurvaturePeak
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Existence and uniqueness of the averaging radius on the periodic
arclength lift, its continuity and the reduction to a single uniform
weighted energy estimate. -/

noncomputable section
open Set MeasureTheory Filter
namespace LengthGrowth.AveragedEnergy

variable (c : ClosedFrenetCurve)

def localMass (x r : ℝ) : ℝ :=
  r^2 * ∫ z, kernel z * (c.curvature (x - r * z)^2 / 2)

private def profile (x r y : ℝ) : ℝ :=
  kernel (y / r) * (c.curvature (x - y)^2 / 2)

theorem kernel_continuous : Continuous kernel := by
  unfold kernel
  exact (continuous_const.add continuous_norm).rpow_const
    (fun z => Or.inl (show (1:ℝ) + ‖z‖ ≠ 0 by positivity))

private theorem profile_continuous (x r : ℝ) : Continuous (profile c x r) :=
  (kernel_continuous.comp (continuous_id.div_const r)).mul
    (((c.curvature_continuous.comp (continuous_const.sub continuous_id)).pow 2).div_const 2)

private theorem density_bound : ∃ H : ℝ, ∀ u, c.curvature u ^ 2 / 2 ≤ H := by
  obtain ⟨s,_,_,_,cap⟩ := c.exists_curvature_peak
  refine ⟨c.curvature s ^ 2 / 2, fun u => div_le_div_of_nonneg_right ?_ (by norm_num)⟩
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (cap u) 2

private theorem pointwise_bound {u z H : ℝ} (cap : c.curvature u ^ 2 / 2 ≤ H) :
    ‖kernel z * (c.curvature u ^ 2 / 2)‖ ≤ kernel z * H := by
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (kernel_nonneg _) (by positivity))]
  exact mul_le_mul_of_nonneg_left cap (kernel_nonneg _)

theorem localMass_continuous :
    Continuous (fun p : ℝ × ℝ => localMass c p.1 p.2) := by
  obtain ⟨H,cap⟩ := density_bound c
  let f := fun (p : ℝ × ℝ) (z : ℝ) => kernel z * (c.curvature (p.1 - p.2 * z)^2 / 2)
  have cf (p : ℝ × ℝ) : Continuous (f p) :=
    kernel_continuous.mul (((c.curvature_continuous.comp
      (continuous_const.sub (continuous_const.mul continuous_id))).pow 2).div_const 2)
  have cp (z : ℝ) : Continuous (fun p => f p z) :=
    continuous_const.mul (((c.curvature_continuous.comp
      (continuous_fst.sub (continuous_snd.mul continuous_const))).pow 2).div_const 2)
  exact (continuous_snd.pow 2).mul (continuous_of_dominated (F := f)
    (fun p => (cf p).aestronglyMeasurable)
    (fun p => Eventually.of_forall (fun z => pointwise_bound c (cap _)))
    (kernel_integrable.mul_const H) (Eventually.of_forall cp))

private theorem profile_integrable (x : ℝ) {r : ℝ} (hr : 0 < r) :
    Integrable (profile c x r) := by
  obtain ⟨H,cap⟩ := density_bound c
  have h : Integrable (fun y : ℝ => kernel (y/r)) := by
    simp only [div_eq_mul_inv]
    exact kernel_integrable.comp_mul_right' (inv_ne_zero hr.ne')
  exact (h.mul_const H).mono' (profile_continuous c x r).aestronglyMeasurable
    (Eventually.of_forall (fun y => pointwise_bound c (cap _)))

private theorem profile_mass (x : ℝ) {r : ℝ} (hr : 0 < r) :
    localMass c x r = r * ∫ y, profile c x r y := by
  have h := Measure.integral_comp_div (fun z => kernel z * (c.curvature (x - r * z)^2 / 2)) r
  simp only [abs_of_pos hr, smul_eq_mul, mul_div_cancel₀ _ hr.ne'] at h
  unfold localMass profile
  rw [h]
  ring

theorem localMass_integral (x : ℝ) {r : ℝ} (hr : 0 < r) :
    localMass c x r =
      r * ∫ y, kernel ((x-y)/r) * (c.curvature y ^ 2 / 2) := by
  have h := Measure.integral_comp_mul_left (fun t => profile c x r (x+t)) (-1)
  rw [integral_add_left_eq_self] at h
  simp only [neg_one_mul, ← sub_eq_add_neg, show |(-1:ℝ)⁻¹| = 1 by norm_num,
    one_smul] at h
  rw [profile_mass c x hr, ← h]
  simp only [profile, sub_sub_cancel]

private theorem integral_pos (x : ℝ) {r : ℝ} (hr : 0 < r) :
    0 < ∫ y, profile c x r y := by
  obtain ⟨s,_,hp,_,_⟩ := c.exists_curvature_peak
  apply integral_pos_of_integrable_nonneg_nonzero (x := x-s) (profile_continuous c x r)
    (profile_integrable c x hr) (fun _ => mul_nonneg (kernel_nonneg _) (by positivity))
  unfold profile kernel
  rw [sub_sub_cancel]
  have hn := abs_pos.mp hp
  positivity

private theorem profile_mono (x : ℝ) {r s : ℝ} (hr : 0 < r) (le : r ≤ s) :
    (∫ y, profile c x r y) ≤ ∫ y, profile c x s y := by
  have hs := hr.trans_le le
  apply integral_mono (profile_integrable c x hr) (profile_integrable c x hs)
  intro y
  unfold profile kernel
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by norm_num)
  simp only [norm_div, Real.norm_of_nonneg hs.le, Real.norm_of_nonneg hr.le]
  exact add_le_add_right (div_le_div_of_nonneg_left (norm_nonneg _) hr le) _

theorem localMass_strictMono (x : ℝ) : StrictMonoOn (localMass c x) (Ioi 0) := by
  intro r hr s hs lt
  rw [profile_mass c x hr, profile_mass c x hs]
  exact (mul_lt_mul_of_pos_right lt (integral_pos c x hr)).trans_le
    (mul_le_mul_of_nonneg_left (profile_mono c x hr lt.le) (le_of_lt hs))

theorem exists_unique_radius (x : ℝ) : ∃! r : ℝ, 0 < r ∧ localMass c x r = 1 := by
  let d := ∫ y, profile c x 1 y
  have hd : 0 < d := integral_pos c x one_pos
  let r := max 1 d⁻¹
  have h1 : 1 ≤ r := le_max_left _ _
  have hr : 0 < r := one_pos.trans_le h1
  have cap : 1 ≤ localMass c x r := by
    rw [profile_mass c x hr]
    calc
      _ = d⁻¹ * d := (inv_mul_cancel₀ hd.ne').symm
      _ ≤ r * d := mul_le_mul_of_nonneg_right (le_max_right _ _) hd.le
      _ ≤ _ := mul_le_mul_of_nonneg_left (profile_mono c x one_pos h1) hr.le
  have cf : Continuous (localMass c x) :=
    (localMass_continuous c).comp (continuous_const.prodMk continuous_id)
  have zero : localMass c x 0 = 0 := by simp [localMass]
  obtain ⟨a,ha,ma⟩ := intermediate_value_Icc hr.le cf.continuousOn
    (show (1:ℝ) ∈ Icc (localMass c x 0) (localMass c x r) from ⟨by rw [zero]; norm_num,cap⟩)
  have ap : 0 < a := lt_of_le_of_ne ha.1 (fun eq => by rw [← eq,zero] at ma; norm_num at ma)
  exact ⟨a, ⟨ap,ma⟩, fun _ hb => (localMass_strictMono c x).injOn hb.1 ap (hb.2.trans ma.symm)⟩

def radius (x : ℝ) : ℝ := Classical.choose (exists_unique_radius c x).exists

theorem radius_spec (x : ℝ) : 0 < radius c x ∧ localMass c x (radius c x) = 1 :=
  Classical.choose_spec (exists_unique_radius c x).exists

theorem radius_periodic : Function.Periodic (radius c) c.period := by
  intro x
  apply (exists_unique_radius c x).unique
  · have h := radius_spec c (x+c.period)
    unfold localMass at h
    simp only [add_sub_right_comm x c.period, c.curvature_periodic _] at h
    exact h
  · exact radius_spec c x

theorem localMass_scaling (x : ℝ) {r s : ℝ} (hr : 0 < r) (le : r ≤ s) :
    localMass c x r / r ≤ localMass c x s / s := by
  have hs := hr.trans_le le
  rw [profile_mass c x hr, profile_mass c x hs, mul_div_cancel_left₀ _ hr.ne',
    mul_div_cancel_left₀ _ hs.ne']
  exact profile_mono c x hr le

theorem localMass_small (x : ℝ) {r : ℝ} (hr : 0 < r) (le : r ≤ radius c x) :
    localMass c x r ≤ r / radius c x := by
  have p := localMass_scaling c x hr le
  rw [(radius_spec c x).2, div_le_iff₀ hr, one_div, inv_mul_eq_div] at p
  exact p

theorem localMass_large (x : ℝ) {r : ℝ} (le : radius c x ≤ r) :
    r / radius c x ≤ localMass c x r := by
  have hp := (radius_spec c x).1
  have p := localMass_scaling c x hp le
  rw [(radius_spec c x).2, le_div_iff₀ (hp.trans_le le), one_div, inv_mul_eq_div] at p
  exact p

theorem radius_continuous : Continuous (radius c) := by
  have ct (r : ℝ) : Continuous (fun x => localMass c x r) :=
    (localMass_continuous c).comp (continuous_id.prodMk continuous_const)
  rw [continuous_iff_continuousAt]
  intro x
  apply tendsto_order.mpr
  constructor
  · intro r less
    rcases lt_or_ge 0 r with hr | hr
    · have low := localMass_strictMono c x hr (radius_spec c x).1 less
      rw [(radius_spec c x).2] at low
      filter_upwards [(ct r).continuousAt.eventually_lt continuousAt_const low] with y h
      apply (localMass_strictMono c y).lt_iff_lt hr (radius_spec c y).1 |>.mp
      rwa [(radius_spec c y).2]
    · exact Eventually.of_forall (fun y => hr.trans_lt (radius_spec c y).1)
  · intro r more
    have hr := (radius_spec c x).1.trans more
    have high := localMass_strictMono c x (radius_spec c x).1 hr more
    rw [(radius_spec c x).2] at high
    filter_upwards [continuousAt_const.eventually_lt (ct r).continuousAt high] with y h
    apply (localMass_strictMono c y).lt_iff_lt (radius_spec c y).1 hr |>.mp
    rwa [(radius_spec c y).2]

theorem radius_normalized : normalizedRadius c (radius c) :=
  ⟨radius_continuous c, fun s _ => radius_spec c s⟩

end LengthGrowth.AveragedEnergy

namespace LengthGrowth.ActualFlow.ForwardImmersion
open LengthGrowth.AveragedEnergy

theorem decay_from_radius_weight (c : ForwardImmersion) (flow : c.IsNormalFEF)
    {β M : ℝ} (hb : 0 < β) (small : β < 3) (mp : 0 < M)
    (bound : ∀ t : ℝ, ∀ ht : 0 ≤ t,
      let γ := (c.regularPositionAt ht).closedFrenetCurve
      weightedEnergy γ (radius γ) β ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t → c.energy t ≤ C * (1+t)^(-β/(6-2*β)) :=
  c.decay_from_averaged_bending flow hb small mp
    (fun t ht => ⟨_, radius_normalized _, bound t ht⟩)

end LengthGrowth.ActualFlow.ForwardImmersion
#print axioms LengthGrowth.ActualFlow.ForwardImmersion.decay_from_radius_weight
