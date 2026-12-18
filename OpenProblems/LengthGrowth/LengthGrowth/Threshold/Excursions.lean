import LengthGrowth.Threshold.Energy

/-! # Positive intrinsic density of the simultaneous excursions -/

noncomputable section
open Set MeasureTheory
open scoped ContDiff
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

namespace LengthGrowth.Threshold

open LengthGrowth.ActualFlow
open Filter Topology
namespace Dynamics
variable (c : ForwardImmersion)

def Signed : Prop :=
  (∀ᶠ t in atTop, ∀ u, 0 < curvature (c.position t) u) ∨
  (∀ᶠ t in atTop, ∀ u, curvature (c.position t) u < 0)
def Excursions (t : ℝ) : Prop :=
  (∃ u ∈ Icc 0 c.period, curvature (c.position t) u < -7*r c t/8) ∧
  (∃ v ∈ Icc 0 c.period, 7*r c t/8 < curvature (c.position t) v)

theorem excursion_iff (t : ℝ) : Excursions c t ↔ ¬ Pinched c t := by
  unfold Excursions Pinched separated
  simp only [not_or,not_forall,not_le,exists_prop]

theorem forced (hf : c.IsNormalFEF) {t : ℝ} (ht : 0 < t)
    (hu : K c^2 < U c t) (h : 0 ≤ deriv (U c) t) : Excursions c t := by
  apply (excursion_iff c t).mpr
  intro pinch
  have hd : 0 < deficit c t := sub_pos.mpr hu
  have hn := h.trans (decrease c hf ht pinch)
  have v := radius_pos c ht.le
  have j : 0 < gap / 2 * (r c t)^4 * deficit c t := by unfold gap; positivity
  linarith only [hn,j]

theorem signed (hf : c.IsNormalFEF) (hu : Minimal c) : Signed c := by
  rcases (turn_ne c hu).lt_or_gt with hn|hp
  · right
    filter_upwards [uniform_limit c hf hu _ (neg_pos.mpr hn),
      eventually_ge_atTop 0] with t h ht u
    have v := (abs_lt.mp (h u).1).2
    exact neg_of_mul_neg_right (by linarith only [v]) (c.length_pos ht).le
  · left
    filter_upwards [uniform_limit c hf hu _ hp,eventually_ge_atTop 0] with t h ht u
    have v := (abs_lt.mp (h u).1).1
    exact pos_of_mul_pos_right (by linarith only [v]) (c.length_pos ht).le

theorem signed_pinched (hs : Signed c) : ∀ᶠ t in atTop, Pinched c t := by
  rcases hs with h|h
  · filter_upwards [h,eventually_ge_atTop 0] with t ht h0
    left
    intro u _
    linarith only [radius_pos c h0,ht u]
  · filter_upwards [h,eventually_ge_atTop 0] with t ht h0
    right
    intro u _
    linarith only [radius_pos c h0,ht u]

theorem pinched_iff (hf : c.IsNormalFEF) : Minimal c ↔ ∀ᶠ t in atTop, Pinched c t := by
  refine ⟨fun hu => signed_pinched c (signed c hf hu),fun h => ?_⟩
  obtain ⟨s,hs⟩ := eventually_atTop.mp (h.and (eventually_ge_atTop 0))
  exact product_limit c hf (hs _ le_rfl).2 (fun t ht => (hs t ht.le).1)

theorem critical_excursions (hf : c.IsNormalFEF) (hu : ¬ Minimal c) :
    ∃ᶠ t in atTop, Excursions c t := by
  exact (not_eventually.mp ((pinched_iff c hf).not.mp hu)).mono fun t h => (excursion_iff c t).mpr h

theorem zero_turn (hf : c.IsNormalFEF) (hz : K c = 0) :
    ∀ A : ℝ, ∃ t > A, Excursions c t := by
  intro A
  have h := critical_excursions c hf fun hu => turn_ne c hu hz
  obtain ⟨t,he,ht⟩ := (h.and_eventually (eventually_gt_atTop A)).exists
  exact ⟨t,ht,he⟩

end Dynamics

end LengthGrowth.Threshold

namespace LengthGrowth.Threshold

open LengthGrowth.ActualFlow
open Filter Topology
namespace Dynamics
variable (c : ForwardImmersion)

def tick (t : ℝ) := r c t ^ 4
def elapsed (t : ℝ) := ∫ y in (0:ℝ)..t, tick c y
def times := {t : ℝ | 0 < t ∧ Excursions c t}
def spending (t : ℝ) := ∫ y in Ioc (0:ℝ) t ∩ times c, tick c y

theorem radius_continuous : ContinuousOn (r c) (Ici 0) :=
  (U_continuous c).sqrt.div c.length_continuousOn (fun _ ht => (c.length_pos ht).ne')

theorem tick_continuous : ContinuousOn (tick c) (Ici 0) := (radius_continuous c).pow 4

theorem tick_integrable {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (tick c) volume 0 t :=
  ((tick_continuous c).mono (fun _ hx => hx.1)).intervalIntegrable_of_Icc ht

theorem open_times : IsOpen (times c) := by
  apply isOpen_iff_mem_nhds.mpr
  intro t h
  obtain ⟨ht,⟨u,hu,lo⟩,v,hv,hi⟩ := h
  have a (w : ℝ) : ContinuousAt (fun x => curvature (c.position x) w) t := by
    have cc : ContinuousOn (fun x => curvature (c.position x) w) (Ioi (0:ℝ)) :=
      c.interior.curvature_joint_smooth.continuousOn.comp
        (f:=fun x => (x,w)) (continuous_id.prodMk continuous_const).continuousOn
        (fun _ h => ⟨h,mem_univ _⟩)
    exact cc.continuousAt (Ioi_mem_nhds ht)
  have e := (radius_continuous c).continuousAt (Ici_mem_nhds ht)
  have l : ContinuousAt (fun x => -7*r c x/8) t :=
    (continuousAt_const.mul e).div_const _
  have j : ContinuousAt (fun x => 7*r c x/8) t :=
    (continuousAt_const.mul e).div_const _
  filter_upwards [Ioi_mem_nhds ht,(l.sub (a u)).eventually_const_lt (sub_pos.mpr lo),
    ((a v).sub j).eventually_const_lt (sub_pos.mpr hi)] with x hx hb hd
  exact ⟨hx,⟨u,hu,sub_pos.mp hb⟩,v,hv,sub_pos.mp hd⟩

theorem spent {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable ((times c).indicator (tick c)) volume 0 t ∧
      (∫ x in (0:ℝ)..t, (times c).indicator (tick c) x) = spending c t := by
  have hm := (open_times c).measurableSet
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
    exact Integrable.indicator ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp
      (tick_integrable c ht)) hm
  · rw [intervalIntegral.integral_of_le ht,setIntegral_indicator hm,spending]

theorem elapsed_deriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt (elapsed c) (tick c t) t := by
  have hc := tick_continuous c
  exact intervalIntegral.integral_hasDerivAt_right (tick_integrable c ht.le)
    ((hc.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi t ht)
    (hc.continuousAt (Ici_mem_nhds ht))

theorem elapsed_continuous {t : ℝ} (ht : 0 ≤ t) : ContinuousOn (elapsed c) (Icc 0 t) := by
  have h := intervalIntegral.continuousOn_primitive_interval
    (f:=tick c) (μ:=volume) (a:=0) (b:=t)
  rw [uIcc_of_le ht] at h
  exact h ((tick_continuous c).mono (fun _ hx => hx.1) |>.integrableOn_Icc)

end Dynamics

end LengthGrowth.Threshold

namespace LengthGrowth.Threshold

open LengthGrowth.ActualFlow
open Filter Topology
namespace Dynamics
variable (c : ForwardImmersion)

theorem accumulated (hf : c.IsNormalFEF) {t : ℝ} (ht : 0 ≤ t) :
    upper c t ≤ upper c 0 * Real.exp (2 * elapsed c t) := by
  rcases ht.eq_or_lt with ht|ht
  · simp [←ht,elapsed]
  let g := fun x => upper c x * Real.exp (-(2 * elapsed c x))
  have h : ContinuousOn g (Icc 0 t) :=
    ((upper_continuous c).mono (fun _ hx => hx.1)).mul
      (Real.continuous_exp.comp_continuousOn (((continuousOn_const (c:=2)).mul
        (elapsed_continuous c ht.le)).neg))
  have d (x : ℝ) (hx : x ∈ Ioo 0 t) :
      HasDerivAt g ((deriv (upper c) x - 2*U c x^6)*Real.exp (-(2*elapsed c x))) x := by
    apply ((upper_rate c hf hx.1).1.mul
      (((elapsed_deriv c hx.1).const_mul 2).neg.exp)).congr_deriv
    simp only [Pi.neg_apply]
    rw [tick,←upper_scale c hx.1.le]
    ring
  obtain ⟨x,hx,eq⟩ := exists_hasDerivAt_eq_slope g _ ht h d
  have a := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (upper_rate c hf hx.1).2)
    (Real.exp_pos (-(2*elapsed c x))).le
  rw [eq,div_le_iff₀ (sub_pos.mpr ht),zero_mul,sub_nonpos] at a
  have e0 : elapsed c 0 = 0 := by simp [elapsed]
  simpa only [g,e0,mul_zero,neg_zero,Real.exp_zero,mul_one,Real.exp_neg,
    ←div_eq_mul_inv,div_one,div_le_iff₀ (Real.exp_pos _)] using a

theorem clock_bound (hf : c.IsNormalFEF) {t B : ℝ} (ht : 0 ≤ t)
    (hb : 0 < B) (h : ∀ x ∈ Ioo 0 t, B ≤ U c x) :
    1 + (2*B^6/upper c 0)*t ≤ Real.exp (2*elapsed c t) := by
  rcases ht.eq_or_lt with ht|ht
  · simp [←ht,elapsed]
  let g := fun x => Real.exp (2*elapsed c x)
  have a : ContinuousOn g (Icc 0 t) :=
    Real.continuous_exp.comp_continuousOn ((continuousOn_const (c:=2)).mul (elapsed_continuous c ht.le))
  have d (x : ℝ) (hx : x ∈ Ioo 0 t) :
      HasDerivAt g (g x * (2*tick c x)) x :=
    ((elapsed_deriv c hx.1).const_mul 2).exp
  obtain ⟨x,hx,eq⟩ := exists_hasDerivAt_eq_slope g _ ht a d
  have q : 2*B^6/upper c 0 ≤ g x * (2*tick c x) := by
    apply (div_le_iff₀ (upper_pos c le_rfl)).mpr
    have h1 := mul_le_mul_of_nonneg_left (accumulated c hf hx.1.le)
      (show 0 ≤ r c x ^ 4 by positivity)
    rw [upper_scale c hx.1.le] at h1
    unfold g tick
    linarith only [h1,pow_le_pow_left₀ hb.le (h x hx) 6]
  rw [eq,sub_zero,le_div_iff₀ ht,show g 0 = 1 by simp [g,elapsed]] at q
  change _ ≤ g t
  linarith only [q]

theorem divergent (hf : c.IsNormalFEF) : Tendsto (elapsed c) atTop atTop := by
  have ha : 0 < 2*(4*Real.pi^2)^6 / upper c 0 := by positivity [upper_pos c (le_refl 0)]
  have tend := tendsto_atTop_add_const_left atTop 1 (tendsto_id.const_mul_atTop ha)
  apply tendsto_atTop.2
  intro M
  filter_upwards [tend.eventually_ge_atTop (Real.exp (2*M)),eventually_ge_atTop 0] with t he ht
  have a := Real.exp_le_exp.mp (he.trans
    (clock_bound c hf ht (by positivity : 0 < 4*Real.pi^2) (fun _ hx => U_floor c hx.1.le)))
  simp only [id_eq] at a
  linarith only [a]

end Dynamics

end LengthGrowth.Threshold

namespace LengthGrowth.Threshold

open LengthGrowth.ActualFlow
open Filter Topology
namespace Dynamics
variable (c : ForwardImmersion)

def logRate (t : ℝ) :=
  2*(c.energy t*c.lengthRate t - c.length t*c.dissipation t)/U c t

theorem log_integral (hf : c.IsNormalFEF) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (logRate c) volume 0 t ∧
      (∫ u in (0:ℝ)..t,logRate c u) = Real.log (U c t) - Real.log (U c 0) := by
  have cc : ContinuousOn (logRate c) (Ici 0) :=
    (continuousOn_const.mul ((c.energy_continuousOn.mul c.lengthRate_continuousOn).sub
      (c.length_continuousOn.mul c.dissipation_continuousOn))).div (U_continuous c)
        (fun _ hx => (U_pos c hx).ne')
  have i := (cc.mono (fun _ hx => hx.1)).intervalIntegrable_of_Icc (μ:=volume) ht
  refine ⟨i,intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f:=fun u => Real.log (U c u)) ht ?_ ?_ i⟩
  · exact ((U_continuous c).log (fun _ hx => (U_pos c hx).ne')).mono (fun _ hx => hx.1)
  · exact fun _ hx => (U_deriv c hf hx.1).log (U_pos c hx.1.le).ne'

theorem charge_upper {t : ℝ} (ht : 0 ≤ t) :
    logRate c t ≤ (1/8)*tick c t := by
  have hu := U_pos c ht
  have a : r c t^4 * U c t^2 = 16*c.energy t^4 := by
    have h : r c t ^ 2 * U c t = 4 * c.energy t^2 := by
      rw [U_id]
      linear_combination (2*c.energy t)*(rms c ht)
    linear_combination (r c t^2 * U c t + 4*c.energy t^2)*h
  unfold logRate tick
  apply (div_le_iff₀ hu).mpr
  apply le_of_mul_le_mul_right _ hu
  have v := c.normalizedProduct_sq_rate_le_energy_fourth ht
  rw [U_id] at a ⊢
  linarith only [a,v]

theorem charge_lower (hf : c.IsNormalFEF) {t b : ℝ} (ht : 0 < t)
    (hh : b * U c t ≤ gap/2*deficit c t) (h : Pinched c t) :
    logRate c t + b*tick c t ≤ 0 := by
  have k := decrease c hf ht h
  rw [(U_deriv c hf ht).deriv] at k
  unfold logRate tick
  rw [←le_neg_iff_add_nonpos_right,div_le_iff₀ (U_pos c ht.le)]
  linarith only [k,mul_le_mul_of_nonneg_left hh (show 0 ≤ r c t^4 by positivity)]

theorem outside (hf : c.IsNormalFEF) {t b : ℝ} (ht : 0 < t)
    (hh : b * U c t ≤ gap/2*deficit c t) :
    logRate c t + b*tick c t ≤ (1/8+b)*(times c).indicator (tick c) t := by
  by_cases h : Excursions c t
  · rw [indicator_of_mem (show t ∈ times c from ⟨ht,h⟩)]
    linarith only [charge_upper c ht.le]
  · rw [indicator_of_notMem (show t ∉ times c from fun a => h a.2),mul_zero]
    exact charge_lower c hf ht hh (not_not.mp ((excursion_iff c t).not.mp h))

end Dynamics

end LengthGrowth.Threshold

namespace LengthGrowth.Threshold

open LengthGrowth.ActualFlow
open Filter Topology
namespace Dynamics
variable (c : ForwardImmersion)

def fraction := (gap/2) * ((wall c - K c ^ 2) / wall c)
def share := fraction c / (1/8+fraction c)
def allowanceCost := (Real.log (U c 0) - Real.log (4*Real.pi^2))/(1/8+fraction c)

theorem fraction_pos : 0 < fraction c := by
  have u := sub_pos.mpr (over_minimum c)
  have v := lt_of_le_of_lt (sq_nonneg _) (over_minimum c)
  unfold fraction gap
  positivity

theorem fraction_bound (hf : c.IsNormalFEF) (h : ¬ Minimal c) {t : ℝ} (ht : 0 ≤ t) :
    fraction c * U c t ≤ gap/2 * deficit c t := by
  have hw := lt_of_le_of_lt (sq_nonneg _) (over_minimum c)
  unfold fraction deficit
  by_cases hz : K c = 0
  · rw [hz,zero_pow (by norm_num),sub_zero,sub_zero,div_self hw.ne',mul_one]
  have he : wall c < U c t := lt_of_not_ge (fun h1 => h (basin c hf hz ht h1))
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num [gap])
  field_simp
  linarith only [mul_le_mul_of_nonneg_left he.le (sq_nonneg (K c))]

theorem accounting (hf : c.IsNormalFEF) (h : ¬ Minimal c) {t : ℝ} (ht : 0 ≤ t) :
    Real.log (U c t) - Real.log (U c 0) + fraction c * elapsed c t ≤
      (1/8+fraction c)*spending c t := by
  obtain ⟨h1,e⟩ := log_integral c hf ht
  obtain ⟨h2,u⟩ := spent c ht
  have h3 := (tick_integrable c ht).const_mul (fraction c)
  have g := intervalIntegral.integral_mono_on_of_le_Ioo ht (h1.add h3)
    (h2.const_mul (1/8+fraction c))
    (fun _ hx => outside c hf hx.1 (fraction_bound c hf h hx.1.le))
  rwa [intervalIntegral.integral_add h1 h3,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,e,u] at g

theorem proportion (hf : c.IsNormalFEF) (h : ¬ Minimal c) {t : ℝ} (ht : 0 ≤ t) :
    share c * elapsed c t - allowanceCost c ≤ spending c t := by
  have q := accounting c hf h ht
  have a := Real.log_le_log (by positivity) (U_floor c ht)
  have h0 : 0 < 1/8+fraction c := by positivity [fraction_pos c]
  unfold share allowanceCost
  rw [div_mul_eq_mul_div,←sub_div,div_le_iff₀ h0]
  linarith only [a,q]

theorem positive_share : 0 < share c := by unfold share; positivity [fraction_pos c]

theorem zero_share (h : K c = 0) : share c = 59/8251 := by
  have hw := lt_of_le_of_lt (sq_nonneg _) (over_minimum c)
  rw [share,fraction,h,zero_pow (by norm_num),sub_zero,div_self hw.ne',gap]
  norm_num

theorem density (hf : c.IsNormalFEF) (h : ¬ Minimal c)
    {a : ℝ} (ha : a < share c) :
    ∀ᶠ t in atTop, a*elapsed c t ≤ spending c t := by
  filter_upwards [eventually_ge_atTop 0,
    (divergent c hf).eventually_gt_atTop (allowanceCost c / (share c - a))] with t ht he
  linarith only [proportion c hf h ht,(div_lt_iff₀ (sub_pos.mpr ha)).mp he]

theorem excursions_diverge (hf : c.IsNormalFEF) (h : ¬ Minimal c) :
    Tendsto (spending c) atTop atTop :=
  tendsto_atTop_mono' atTop (density c hf h (half_lt_self (positive_share c)))
    ((divergent c hf).const_mul_atTop (half_pos (positive_share c)))

end Dynamics

end LengthGrowth.Threshold

#print axioms LengthGrowth.Threshold.Dynamics.forced
#print axioms LengthGrowth.Threshold.Dynamics.pinched_iff
#print axioms LengthGrowth.Threshold.Dynamics.zero_turn
#print axioms LengthGrowth.Threshold.Dynamics.spent
#print axioms LengthGrowth.Threshold.Dynamics.elapsed_deriv
#print axioms LengthGrowth.Threshold.Dynamics.clock_bound
#print axioms LengthGrowth.Threshold.Dynamics.divergent
#print axioms LengthGrowth.Threshold.Dynamics.outside
#print axioms LengthGrowth.Threshold.Dynamics.log_integral
#print axioms LengthGrowth.Threshold.Dynamics.density
#print axioms LengthGrowth.Threshold.Dynamics.zero_share
#print axioms LengthGrowth.Threshold.Dynamics.excursions_diverge
