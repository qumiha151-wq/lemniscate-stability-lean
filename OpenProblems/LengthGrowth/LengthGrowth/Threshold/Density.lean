import LengthGrowth.ActualFlow.ActualForceDissipation
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import LengthGrowth.Threshold.Comparison

/-! # Differentiation under one-sided logarithmic variation -/

noncomputable section
open Set MeasureTheory
open scoped ContDiff
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

namespace LengthGrowth.Threshold

open Filter Topology Real
namespace Smoothing

/-- The inhomogeneous derivative estimate has a common energy scale. -/
theorem homogeneous {e d : ℝ} (he : 0 < e) (hd : 0 < d) :
    2500000 * (e*d)^(2/3:ℝ) + 32 * e^(1/4:ℝ) * d^(3/4:ℝ)
      ≤ 2500032 * (d + e^5) / e := by
  have h : 0 < d / e^5 := by positivity
  have bound (x : ℝ) (hx : 0 ≤ x) (hy : x ≤ 1) : (d / e^5)^x ≤ (d / e^5)+1 := by
    rcases le_total (d / e^5) 1 with a | a
    · linarith only [h,Real.rpow_le_one h.le a hx]
    · have k := Real.rpow_le_rpow_of_exponent_le a hy
      rw [Real.rpow_one] at k
      linarith only [k]
  have k1 : (e*d)^(2/3:ℝ) = (d/e^5)^(2/3:ℝ) * e^4 := by
    rw [show e*d = d/e^5 * e^6 by field_simp,Real.mul_rpow h.le (by positivity),
      ← Real.rpow_natCast_mul he.le]
    norm_num [Real.rpow_natCast_mul]
  have k2 : e^(1/4:ℝ)*d^(3/4:ℝ) = (d/e^5)^(3/4:ℝ) * e^4 := by
    conv_lhs => rhs; arg 1; rw [show d = d/e^5 * e^5 by field_simp]
    rw [Real.mul_rpow h.le (by positivity),mul_left_comm,← Real.rpow_natCast_mul he.le,
      ← Real.rpow_add he]
    norm_num [Real.rpow_natCast_mul]
  have b1 := mul_le_mul_of_nonneg_right (bound (2/3) (by norm_num) (by norm_num))
    (pow_nonneg he.le 4)
  have b2 := mul_le_mul_of_nonneg_right (bound (3/4) (by norm_num) (by norm_num))
    (pow_nonneg he.le 4)
  rw [mul_assoc 32,k1,k2, show (2500032:ℝ) * (d+e^5)/e = 2500032*((d/e^5+1)*e^4)
    by field_simp]
  linarith only [b1,b2]

end Smoothing

end LengthGrowth.Threshold

namespace LengthGrowth.Threshold

open LengthGrowth.ActualFlow
open Filter Topology
namespace Dynamics
variable (c : ForwardImmersion)

/-- The upward variation of the dimensionless force can be paid for
entirely by the change of scale. -/
def budget (t : ℝ) :=
  Real.log (1 + c.dissipation t / c.energy t^5) - 625010 * Real.log (lower c t)

theorem force_scaled (hf : c.IsNormalFEF) {t : ℝ} (ht : 0 < t) :
    deriv c.dissipation t ≤ 2500032 * (c.dissipation t + c.energy t ^ 5) /
      c.energy t * c.dissipation t := by
  have h := c.actual_force_dissipation_rate hf ht
  have h0 : 0 ≤ c.forceSecondMass t :=
    intervalIntegral.integral_nonneg_of_forall c.period_pos.le
      (fun _ => mul_nonneg (sq_nonneg _) (norm_nonneg _))
  exact (le_add_of_nonneg_right h0).trans (h.trans (mul_le_mul_of_nonneg_right
    (Smoothing.homogeneous (c.energy_pos ht.le) (c.force_dissipation_pos ht.le))
      (c.dissipation_nonneg _)))

theorem lower_id {t : ℝ} (ht : 0 ≤ t) :
    lower c t = 1 / (16 * c.energy t ^ 4) := by
  have hl := c.length_pos ht
  have he := c.energy_pos ht
  rw [lower,U_id]
  field_simp
  ring

theorem speed_id (hf : c.IsNormalFEF) {t : ℝ} (ht : 0 < t) :
    deriv (lower c) t = c.dissipation t / (4 * c.energy t ^ 5) := by
  have hl := c.length_pos ht.le
  have he := c.energy_pos ht.le
  rw [(lower_deriv c hf ht).deriv,U_id]
  field_simp
  ring

theorem budget_deriv (hf : c.IsNormalFEF) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (budget c)
      ((deriv c.dissipation t * c.energy t + 5*c.dissipation t^2) /
        (c.energy t * (c.dissipation t + c.energy t^5)) -
          2500040 * c.dissipation t / c.energy t) t := by
  have ep := c.energy_pos ht.le
  have dp := c.force_dissipation_pos ht.le
  have z : lower c t ≠ 0 := by rw [lower_id c ht.le]; positivity
  have a := ((c.dissipation_differentiable_positive ht).hasDerivAt.div
    ((c.energy_hasDerivAt_normal hf ht).pow 5) (by simp only [Pi.pow_apply]; positivity)).const_add 1
  have b := (lower_deriv c hf ht).differentiableAt.hasDerivAt
  have u := a.log (by change 1 + c.dissipation t / c.energy t ^ 5 ≠ 0; positivity)
  apply (u.sub ((b.log z).const_mul 625010)).congr_deriv
  simp only [Pi.div_apply,Pi.pow_apply,lower_id c ht.le,speed_id c hf ht]
  field_simp
  ring

theorem antitone (hf : c.IsNormalFEF) : AntitoneOn (budget c) (Ioi 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ioi _)
    (fun _ ht => (budget_deriv c hf ht).continuousAt.continuousWithinAt)
    (fun _ ht => (budget_deriv c hf (interior_subset ht)).differentiableAt.differentiableWithinAt)
  intro t hu
  have ht : 0 < t := interior_subset hu
  have ep := c.energy_pos ht.le
  have dp := c.force_dissipation_pos ht.le
  rw [(budget_deriv c hf ht).deriv, sub_nonpos]
  have h := force_scaled c hf ht
  field_simp at h ⊢
  linarith only [h,sq_nonneg (c.dissipation t),
    mul_nonneg dp.le (pow_nonneg ep.le 5)]

end Dynamics

end LengthGrowth.Threshold

namespace LengthGrowth.Threshold

open Filter Topology
namespace Density
variable {p h : ℝ → ℝ} {C A d : ℝ}

def sec (p : ℝ → ℝ) (d t : ℝ) := (p (d*t) - p t)/(d*t-t)
def cost (p : ℝ → ℝ) (C d t : ℝ) := C * Real.log (p (d*t)/p t)

theorem band (hc : 0 ≤ C) (hp : ∀ t, 0 < t → 0 < p t)
    (hd : ∀ t, 0 < t → HasDerivAt p (deriv p t) t)
    (hm : MonotoneOn p (Ioi 0))
    (ha : AntitoneOn (fun t => h (deriv p t) - C * Real.log (p t)) (Ioi 0))
    (hdil : 1 < d) {t : ℝ} (ht : 0 < t) :
    h (sec p d t) - cost p C d t ≤ h (deriv p t) ∧
      h (deriv p (d*t)) ≤ h (sec p d t) + cost p C d t := by
  have hdt : t < d*t := by nlinarith only [mul_lt_mul_of_pos_right hdil ht]
  obtain ⟨u,hu,eq⟩ := exists_hasDerivAt_eq_slope p (deriv p) hdt
    (fun x hx => (hd x (ht.trans_le hx.1)).continuousAt.continuousWithinAt)
    (fun x hx => hd x (ht.trans hx.1))
  have h₁ := ha (show t ∈ Ioi 0 from ht) (ht.trans hu.1) hu.1.le
  have h₂ := ha (show u ∈ Ioi 0 from ht.trans hu.1) (ht.trans hdt) hu.2.le
  have l := mul_le_mul_of_nonneg_left (Real.log_le_log (hp t ht)
    (hm ht (ht.trans hu.1) hu.1.le)) hc
  have r := mul_le_mul_of_nonneg_left (Real.log_le_log (hp u (ht.trans hu.1))
    (hm (ht.trans hu.1) (ht.trans hdt) hu.2.le)) hc
  dsimp only at h₁ h₂
  rw [sec,←eq,cost,Real.log_div (hp _ (ht.trans hdt)).ne' (hp t ht).ne']
  constructor <;> linarith only [h₁,h₂,l,r]

theorem sec_limit (hp : Tendsto (fun t => p t/t) atTop (𝓝 A)) (hd : 1 < d) :
    Tendsto (sec p d) atTop (𝓝 A) := by
  have dp : 0 < d := zero_lt_one.trans hd
  have a : Tendsto (fun t : ℝ => d*t) atTop atTop := tendsto_id.const_mul_atTop dp
  have q := (((hp.comp a).const_mul d).sub hp).div_const (d-1)
  rw [show (d*A-A)/(d-1) = A by field_simp [sub_ne_zero.mpr hd.ne']] at q
  refine q.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  change (d*(p (d*t)/(d*t))-p t/t)/(d-1) = _
  unfold sec
  rw [show d*t-t=(d-1)*t by ring]
  field_simp [sub_ne_zero.mpr hd.ne']

theorem cost_limit (C : ℝ) (hp : Tendsto (fun t => p t/t) atTop (𝓝 A)) (ha : 0 < A)
    (hd : 1 < d) : Tendsto (cost p C d) atTop (𝓝 (C * Real.log d)) := by
  have dp : 0 < d := zero_lt_one.trans hd
  have a : Tendsto (fun t : ℝ => d*t) atTop atTop := tendsto_id.const_mul_atTop dp
  have q := ((hp.comp a).const_mul d).div hp ha.ne'
  rw [mul_div_cancel_right₀ _ ha.ne'] at q
  have v : Tendsto (fun t => p (d*t)/p t) atTop (𝓝 d) := by
    refine q.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    change (d*(p (d*t)/(d*t)))/(p t/t) = _
    field_simp
  exact (v.log dp.ne').const_mul C

end Density

end LengthGrowth.Threshold

namespace LengthGrowth.Threshold

open Filter Topology
namespace Density
variable {p h : ℝ → ℝ} {C A d : ℝ}

theorem small_dilation {ε : ℝ} (he : 0 < ε) (hc : 0 ≤ C) :
    ∃ d : ℝ, 1 < d ∧ C * Real.log d < ε := by
  have h : 0 < C+1 := by linarith
  have hp : 0 < ε/(C+1) := by positivity
  refine ⟨Real.exp (ε/(C+1)),Real.one_lt_exp_iff.mpr hp,?_⟩
  rw [Real.log_exp]
  linarith only [hp,mul_div_cancel₀ ε h.ne']

/-- A differentiation theorem for linear growth. The derivative may
oscillate. Only its upward variation in logarithmic scale is controlled. -/
theorem transformed (hc : 0 ≤ C) (hp : ∀ t, 0 < t → 0 < p t)
    (hd : ∀ t, 0 < t → HasDerivAt p (deriv p t) t)
    (hm : MonotoneOn p (Ioi 0))
    (ha : AntitoneOn (fun t => h (deriv p t) - C * Real.log (p t)) (Ioi 0))
    (hl : Tendsto (fun t => p t/t) atTop (𝓝 A)) (hap : 0 < A) (ch : ContinuousAt h A) :
    Tendsto (fun t => h (deriv p t)) atTop (𝓝 (h A)) := by
  apply tendsto_order.mpr
  constructor
  · intro a hlt
    obtain ⟨d,hdil,v⟩ := small_dilation (sub_pos.mpr hlt) hc
    have b := (ch.tendsto.comp (sec_limit hl hdil)).sub (cost_limit C hl hap hdil)
    have ev := b.eventually_const_lt (show a < h A - C * Real.log d by linarith only [v])
    filter_upwards [eventually_gt_atTop 0,ev] with t ht hv
    exact hv.trans_le (band hc hp hd hm ha hdil ht).1
  · intro a hlt
    obtain ⟨d,hdil,v⟩ := small_dilation (sub_pos.mpr hlt) hc
    have b := (ch.tendsto.comp (sec_limit hl hdil)).add (cost_limit C hl hap hdil)
    have ev := b.eventually_lt_const (show h A + C * Real.log d < a by linarith only [v])
    have dp : 0 < d := zero_lt_one.trans hdil
    have ht : Tendsto (fun t : ℝ => t/d) atTop atTop := by
      simpa only [div_eq_mul_inv,id_eq] using tendsto_id.atTop_mul_const (inv_pos.mpr dp)
    filter_upwards [eventually_gt_atTop 0,ht.eventually ev] with t h0 hv
    have h1 := (band hc hp hd hm ha hdil (div_pos h0 dp)).2.trans_lt hv
    rwa [mul_div_cancel₀ _ dp.ne'] at h1

theorem differentiation (hc : 0 ≤ C) (hp : ∀ t, 0 < t → 0 < p t)
    (hd : ∀ t, 0 < t → HasDerivAt p (deriv p t) t) (hv : ∀ t, 0 < t → 0 ≤ deriv p t)
    (ha : AntitoneOn (fun t => h (deriv p t) - C * Real.log (p t)) (Ioi 0))
    (hl : Tendsto (fun t => p t/t) atTop (𝓝 A)) (hap : 0 < A)
    (ch : ContinuousAt h A) (mh : StrictMonoOn h (Ici 0)) :
    Tendsto (deriv p) atTop (𝓝 A) := by
  have hm : MonotoneOn p (Ioi 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ioi _)
      (fun _ ht => (hd _ ht).continuousAt.continuousWithinAt)
      (fun _ ht => (hd _ (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun _ ht => hv _ (interior_subset ht))
  have hh := transformed hc hp hd hm ha hl hap ch
  apply tendsto_order.mpr
  constructor
  · intro a ha'
    by_cases a0 : 0 ≤ a
    · filter_upwards [eventually_gt_atTop 0,hh.eventually_const_lt (mh a0 hap.le ha')] with t ht hlt
      exact (mh.lt_iff_lt a0 (hv _ ht)).mp hlt
    exact (eventually_gt_atTop (0:ℝ)).mono fun t ht => (not_le.mp a0).trans_le (hv t ht)
  · intro a ha'
    have a0 := hap.le.trans ha'.le
    filter_upwards [eventually_gt_atTop 0,hh.eventually_lt_const (mh hap.le a0 ha')] with t ht hlt
    exact (mh.lt_iff_lt (hv _ ht) a0).mp hlt

end Density

end LengthGrowth.Threshold

namespace LengthGrowth.Threshold

open LengthGrowth.ActualFlow
open Filter Topology
namespace Dynamics
variable (c : ForwardImmersion)

/-- Any linear asymptote for the inverse fourth power of the energy
differentiates. There is no hypothesis on the length or winding. -/
theorem differentiate (hf : c.IsNormalFEF) {A : ℝ} (ha : 0 < A)
    (h : Tendsto (fun t => lower c t / t) atTop (𝓝 A)) :
    Tendsto (deriv (lower c)) atTop (𝓝 A) := by
  let f := fun x : ℝ => Real.log (1+4*x)
  have hp (t : ℝ) (ht : 0 < t) : 0 < lower c t := by
    have he := c.energy_pos ht.le
    rw [lower_id c ht.le]
    positivity
  have hv (t : ℝ) (ht : 0 < t) : 0 ≤ deriv (lower c) t := by
    rw [speed_id c hf ht]
    exact div_nonneg (c.dissipation_nonneg _) (by positivity [c.energy_pos ht.le])
  have h0 (t : ℝ) (ht : 0 < t) :
      f (deriv (lower c) t) - 625010 * Real.log (lower c t) = budget c t := by
    unfold f budget
    rw [speed_id c hf ht,←mul_div_assoc,mul_div_mul_left _ _ (by norm_num : (4:ℝ) ≠ 0)]
  have hm : AntitoneOn (fun t => f (deriv (lower c) t) - 625010 * Real.log (lower c t))
      (Ioi 0) := by
    intro s hs t ht st
    dsimp only
    rw [h0 _ hs,h0 _ ht]
    exact antitone c hf hs ht st
  refine Density.differentiation (by norm_num) hp
    (fun _ ht => (lower_deriv c hf ht).differentiableAt.hasDerivAt) hv hm h ha ?_ ?_
  · exact ContinuousAt.log (continuousAt_const.add (continuousAt_const.mul continuousAt_id))
      (by positivity)
  · intro x hx y hy lt
    have xp : 0 ≤ x := hx
    exact Real.log_lt_log (by positivity) (by linarith only [lt])

theorem clock_limit (hf : c.IsNormalFEF) (hu : Tendsto (U c) atTop (𝓝 (K c ^ 2))) :
    Tendsto (fun t => lower c t / t) atTop (𝓝 (2 / K c^4)) := by
  have hn := turn_ne c hu
  have h := (limit_of_product c hf hu).div (hu.pow 4) (by positivity)
  rw [show 2*K c ^4/(K c^2)^4=2/K c^4 by field_simp] at h
  apply h.congr
  intro t
  exact div_right_comm _ _ _

/-- The limiting value of the bending energy product fixes even the
pointwise squared normal velocity integral in its natural scale. -/
theorem dissipation_limit (hf : c.IsNormalFEF)
    (hu : Tendsto (U c) atTop (𝓝 (K c ^ 2))) :
    Tendsto (fun t => c.length t ^ 5 * c.dissipation t) atTop (𝓝 (K c ^ 6 / 4)) := by
  have hn := turn_ne c hu
  have hp := differentiate c hf (by positivity) (clock_limit c hf hu)
  have h := (hp.mul (hu.pow 5)).div_const 8
  rw [show 2/K c ^4*(K c^2)^5/8=K c^6/4 by field_simp; ring] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  simp only [(lower_deriv c hf ht).deriv,div_mul_cancel₀ _
    (pow_pos (U_pos c ht.le) 5).ne']
  ring

end Dynamics

end LengthGrowth.Threshold

#print axioms LengthGrowth.Threshold.Smoothing.homogeneous
#print axioms LengthGrowth.Threshold.Dynamics.antitone
#print axioms LengthGrowth.Threshold.Density.band
#print axioms LengthGrowth.Threshold.Density.sec_limit
#print axioms LengthGrowth.Threshold.Density.cost_limit
#print axioms LengthGrowth.Threshold.Density.differentiation
#print axioms LengthGrowth.Threshold.Dynamics.differentiate
#print axioms LengthGrowth.Threshold.Dynamics.dissipation_limit
