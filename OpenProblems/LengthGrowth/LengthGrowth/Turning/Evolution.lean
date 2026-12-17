import LengthGrowth.Turning.Estimate
import LengthGrowth.ActualFlow.NashTurningConservation
import LengthGrowth.ActualFlow.AbsoluteCurvatureCS
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # Smooth immersed curves, the time budget and the length rate -/

noncomputable section
open Set MeasureTheory
open scoped ContDiff
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

namespace LengthGrowth.Turning

open LengthGrowth.ActualFlow

variable {γ : ℝ → ℂ} {T : ℝ}
/-- Verification directly in the material parameter of the immersion. -/
theorem material_slice (hT : 0 < T) (sm : ContDiff ℝ ∞ γ)
    (reg : ∀ u, deriv γ u ≠ 0) (per : Function.Periodic γ T) :
    Slice T (speed γ) (curvature γ) (curvatureGradient γ) (force γ) := by
  refine ⟨hT,speed_pos reg,(speed_smooth sm reg).continuous,(force_smooth sm reg).continuous,
    fun u => ?_,fun u => ?_,?_,?_⟩
  · exact (curvature_hasDerivAt sm reg u).congr_deriv (mul_comm _ _)
  · exact (curvatureGradient_hasDerivAt sm reg u).congr_deriv (by unfold force; ring)
  · simpa only [zero_add] using curvature_periodic sm reg per 0
  · simpa only [zero_add] using curvatureGradient_periodic sm reg per 0

def meanCurvature (γ : ℝ → ℂ) (T : ℝ) :=
  arcTurn γ 0 T / materialLength γ T

def materialFactor (γ : ℝ → ℂ) (T : ℝ) :=
  factor T (speed γ) (curvature γ) (meanCurvature γ T)

/-- Covers any smooth closed immersion of nonzero total signed curvature.
The length, force and curvature all come from the derivatives of γ. -/
theorem geometric (hT : 0 < T) (sm : ContDiff ℝ ∞ γ)
    (reg : ∀ u, deriv γ u ≠ 0) (per : Function.Periodic γ T)
    (hn : arcTurn γ 0 T ≠ 0) :
    (1 ≤ materialFactor γ T ∧ materialFactor γ T ≤ 3) ∧
    (materialFactor γ T = 1 ↔ ∀ u ∈ Icc 0 T, curvature γ u = meanCurvature γ T) ∧
    |arcTurn γ 0 T|^3 * materialFactor γ T / (2 * materialLength γ T ^ 2) ≤
      (∫ u in (0:ℝ)..T, |force γ u| * speed γ u) ∧
    (arcTurn γ 0 T)^6 * materialFactor γ T ^ 2 / (4 * materialLength γ T ^ 5) ≤
      materialDissipation γ T := by
  have p := material_slice hT sm reg per
  have hp : 0 < materialLength γ T := p.length_pos
  have hm : meanCurvature γ T ≠ 0 := div_ne_zero hn hp.ne'
  have he : mass T (speed γ) (curvature γ) =
      meanCurvature γ T * length T (speed γ) := (div_mul_cancel₀ _ hp.ne').symm
  exact ⟨p.factor_bounds hm,p.factor_eq hm,p.free_absolute hm he,p.free_square hm he⟩

end LengthGrowth.Turning

namespace LengthGrowth.Turning

open LengthGrowth.ActualFlow

namespace Flow

variable (c : ForwardImmersion)

/-- The full initial signed turn, retaining the covering number. -/
def turn := arcTurn (c.position 0) 0 c.period

def mean (t : ℝ) := turn c / c.length t

def gainFactor (t : ℝ) :=
  factor c.period (speed (c.position t)) (curvature (c.position t)) (mean c t)

theorem slice {t : ℝ} (ht : 0 ≤ t) :
    Slice c.period (speed (c.position t)) (curvature (c.position t))
      (curvatureGradient (c.position t)) (force (c.position t)) :=
  material_slice c.period_pos (c.position_slice_smooth ht) (c.immersion t ht) (c.periodic t ht)

theorem mean_id (hf : c.IsNormalFEF) {t : ℝ} (ht : 0 ≤ t) :
    mass c.period (speed (c.position t)) (curvature (c.position t)) =
      mean c t * c.length t := by
  rw [mean,div_mul_cancel₀ _ (c.length_pos ht).ne']
  exact c.nash_material_turn_conserved hf ht

theorem factor_control (hn : turn c ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    (1 ≤ gainFactor c t ∧ gainFactor c t ≤ 3) ∧
    (gainFactor c t = 1 ↔ ∀ u ∈ Icc 0 c.period, curvature (c.position t) u = mean c t) := by
  have hm : mean c t ≠ 0 := div_ne_zero hn (c.length_pos ht).ne'
  exact ⟨(slice c ht).factor_bounds hm,(slice c ht).factor_eq hm⟩

theorem rate (hf : c.IsNormalFEF) (hn : turn c ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    (turn c)^6 * (gainFactor c t)^2 / (4 * c.length t ^ 5) ≤ c.dissipation t := by
  have hm : mean c t ≠ 0 := div_ne_zero hn (c.length_pos ht).ne'
  have h := (slice c ht).free_square hm (mean_id c hf ht)
  rw [mean_id c hf ht] at h
  unfold mean at h
  rw [div_mul_cancel₀ _ (c.length_pos ht).ne'] at h
  exact h

theorem energy_derivative (hf : c.IsNormalFEF) (hn : turn c ≠ 0)
    {t : ℝ} (ht : 0 < t) :
    deriv c.energy t ≤ -((turn c)^6 * (gainFactor c t)^2 / (4 * c.length t ^ 5)) := by
  rw [(c.energy_hasDerivAt_normal hf ht).deriv]
  exact neg_le_neg (rate c hf hn ht.le)

theorem factor_continuous (hn : turn c ≠ 0) :
    ContinuousOn (gainFactor c) (Ici 0) := by
  have hm : ContinuousOn (mean c) (Ici 0) :=
    continuousOn_const.div c.length_continuousOn (fun _ ht => (c.length_pos ht).ne')
  have hp : ContinuousOn (fun z : ℝ × ℝ => mean c z.1) (Ici 0 ×ˢ univ) :=
    hm.comp continuous_fst.continuousOn (fun _ hz => hz.1)
  have ck := c.curvature_continuousOn
  have hd : ContinuousOn (fun z : ℝ × ℝ =>
      Clip.distance (mean c z.1) (curvature (c.position z.1) z.2)) (Ici 0 ×ˢ univ) := by
    unfold Clip.distance
    apply ((ck.sub hp).pow 2).div (continuousOn_const.mul ((ck.pow 2).add (hp.pow 2)))
    intro z hz
    have hm : mean c z.1 ≠ 0 := div_ne_zero hn (c.length_pos hz.1).ne'
    change (2:ℝ) * ((curvature (c.position z.1) z.2)^2 + (mean c z.1)^2) ≠ 0
    positivity
  have he : ContinuousOn (fun t => excess c.period (speed (c.position t))
      (curvature (c.position t)) (mean c t)) (Ici 0) :=
    continuousOn_intervalIntegral_forward
      ((hd.mul c.speed_continuousOn).mono (fun _ hz => ⟨hz.1,mem_univ _⟩))
  exact continuousOn_const.add ((continuousOn_const.mul he).div c.length_continuousOn
    (fun _ ht => (c.length_pos ht).ne'))

end Flow

end LengthGrowth.Turning

namespace LengthGrowth.Turning

open Filter Topology
open LengthGrowth.ActualFlow

namespace Flow

variable (c : ForwardImmersion)

def lower (t : ℝ) := (turn c)^6 / (4 * c.length t ^ 5)
def correctedRate (t : ℝ) := lower c t * (gainFactor c t)^2

theorem lower_continuous : ContinuousOn (lower c) (Ici 0) :=
  continuousOn_const.div (continuousOn_const.mul (c.length_continuousOn.pow 5))
    (fun t ht => (mul_pos (by norm_num : (0:ℝ) < 4) (pow_pos (c.length_pos ht) 5)).ne')

theorem corrected_continuous (hn : turn c ≠ 0) : ContinuousOn (correctedRate c) (Ici 0) :=
  (lower_continuous c).mul ((factor_continuous c hn).pow 2)

theorem compare (hf : c.IsNormalFEF) (hn : turn c ≠ 0)
    {t : ℝ} (ht : 0 ≤ t) :
    0 < lower c t ∧ lower c t ≤ correctedRate c t ∧ correctedRate c t ≤ c.dissipation t := by
  have hp := c.length_pos ht
  have h : 0 < lower c t := by unfold lower; positivity
  obtain ⟨⟨g,_⟩,_⟩ := factor_control c hn ht
  refine ⟨h,le_mul_of_one_le_right h.le (one_le_pow₀ g),?_⟩
  unfold correctedRate lower
  rw [div_mul_eq_mul_div]
  exact rate c hf hn ht

/-- The time interval can start at zero. No asymptotic energy assumption. -/
theorem budget (hf : c.IsNormalFEF) (hn : turn c ≠ 0)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    (∫ x in s..t, correctedRate c x) ≤ c.energy s - c.energy t := by
  have sub : Icc s t ⊆ Ici 0 := fun _ hx => hs.trans hx.1
  have h := intervalIntegral.integral_mono_on (μ := volume) hst
    (((corrected_continuous c hn).mono sub).intervalIntegrable_of_Icc hst)
    ((c.dissipation_continuousOn.mono sub).intervalIntegrable_of_Icc hst)
    (fun _ hx => (compare c hf hn (sub hx)).2.2)
  linarith only [h,c.energy_add_integral_dissipation hf hs hst]

theorem tail (hf : c.IsNormalFEF) (hn : turn c ≠ 0) {s : ℝ} (hs : 0 ≤ s) :
    IntegrableOn (correctedRate c) (Ioi s) ∧ (∫ x in Ioi s, correctedRate c x) ≤ c.energy s := by
  have finite : ∀ t, s ≤ t → (∫ x in s..t, correctedRate c x) ≤ c.energy s := by
    intro t ht
    exact (budget c hf hn hs ht).trans (sub_le_self _ (c.energy_nonneg t))
  have hi : IntegrableOn (correctedRate c) (Ioi s) := by
    apply integrableOn_Ioi_of_intervalIntegral_norm_bounded (c.energy s) s _ tendsto_id
    · filter_upwards [eventually_ge_atTop s] with t ht
      apply le_trans _ (finite t ht)
      apply le_of_eq
      apply intervalIntegral.integral_congr
      rw [id_eq,uIcc_of_le ht]
      intro x hx
      have h := compare c hf hn (hs.trans hx.1)
      exact Real.norm_of_nonneg (h.1.le.trans h.2.1)
    · intro t
      exact ((corrected_continuous c hn).mono
        (show Icc s t ⊆ Ici 0 from fun _ hx => hs.trans hx.1)).integrableOn_Icc.mono_set
          Ioc_subset_Icc_self
  exact ⟨hi,le_of_tendsto (intervalIntegral_tendsto_integral_Ioi s hi tendsto_id)
    ((eventually_ge_atTop s).mono finite)⟩

end Flow

end LengthGrowth.Turning

namespace LengthGrowth.Turning

open LengthGrowth.ActualFlow

namespace Flow

variable (c : ForwardImmersion)

theorem equality (hf : c.IsNormalFEF) (hn : turn c ≠ 0)
    {t : ℝ} (ht : 0 ≤ t) :
    lower c t = c.dissipation t ↔
    ∀ u ∈ Icc 0 c.period, curvature (c.position t) u = mean c t := by
  constructor
  · intro e
    obtain ⟨h,hl,hu⟩ := compare c hf hn ht
    obtain ⟨⟨hg,_⟩,eq⟩ := factor_control c hn ht
    apply eq.mp
    have hsq : (gainFactor c t)^2 ≤ 1 := by
      apply le_of_mul_le_mul_left _ h
      rw [mul_one]
      exact hu.trans e.ge
    nlinarith
  · intro hc
    let w := speed (c.position t)
    let f := force (c.position t)
    have he := (slice c ht).constant_force hc
    have id : c.dissipation t = (mean c t^3/2)^2 * c.length t := by
      change mass c.period w (fun u => f u ^ 2) =
        (mean c t^3/2)^2 * length c.period w
      rw [← mass_const]
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le c.period_pos.le]
      intro u hu
      dsimp only [f]
      rw [he u hu]
    rw [id]
    have hp := c.length_pos ht
    unfold lower mean
    field_simp
    norm_num

/-- Equality in the uncorrected integral bound over any nontrivial time
interval is rigid at every time, including its endpoints. -/
theorem interval_rigidity (hf : c.IsNormalFEF) (hn : turn c ≠ 0)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    ((∫ x in s..t, lower c x) = c.energy s - c.energy t) ↔
    ∀ x ∈ Icc s t, ∀ u ∈ Icc 0 c.period, curvature (c.position x) u = mean c x := by
  have sub : Icc s t ⊆ Ici 0 := fun _ hx => hs.trans hx.1
  have he : c.energy s - c.energy t = ∫ x in s..t, c.dissipation x := by
    linarith only [c.energy_add_integral_dissipation hf hs hst.le]
  have le (x : ℝ) (hx : x ∈ Icc s t) : lower c x ≤ c.dissipation x := by
    have h := compare c hf hn (sub hx)
    exact h.2.1.trans h.2.2
  rw [he]
  constructor
  · intro e x hx
    apply (equality c hf hn (sub hx)).mp
    by_contra h
    exact (intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hst
      ((lower_continuous c).mono sub) (c.dissipation_continuousOn.mono sub)
      (fun u hu => le u (Ioc_subset_Icc_self hu))
      ⟨x,hx,lt_of_le_of_ne (le x hx) h⟩).ne e
  · intro hc
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hst.le]
    exact fun x hx => (equality c hf hn (sub hx)).mpr (hc x hx)
end Flow

end LengthGrowth.Turning

namespace LengthGrowth.Turning

namespace Slice

variable {T m a b : ℝ} {w k v f : ℝ → ℝ} (c : Slice T w k v f)
include c

theorem shifted_square (a : ℝ) :
    dissipation T w k f a =
      mass T w (fun u => f u ^ 2) - 2*a * mass T w (fun u => k u*f u) +
        a^2 * mass T w (fun u => k u^2) := by
  have ck := c.continuous_curvature
  have cf := c.continuous_force
  have cw := c.continuous_speed
  have eq : (fun u => (f u-a*k u)^2) =
      fun u => f u^2 - 2*a * (k u*f u) + a^2 * k u^2 := by funext u; ring
  have h1 : Continuous (fun u => 2*a * (k u*f u)) := by fun_prop
  have h2 : Continuous (fun u => a^2*k u^2) := by fun_prop
  unfold dissipation
  erw [eq,mass_add T cw ((cf.pow 2).sub h1) h2,
    mass_sub T cw (cf.pow 2) h1,mass_smul T w (2*a) (fun u => k u*f u),
    mass_smul T w (a^2) (fun u => k u^2)]
  rfl

theorem excess_energy (mean : mass T w k = m * length T w) :
    0 ≤ mass T w (fun u => k u^2) - m^2*length T w := by
  have e : 0 ≤ mass T w (fun u => k u^2-2*m*k u+m^2) :=
    c.nonneg (fun u _ => by linarith only [sq_nonneg (k u-m)])
  have ck := c.continuous_curvature
  have cw := c.continuous_speed
  have h : Continuous (fun u => 2*m*k u) := by fun_prop
  erw [mass_add T cw ((ck.pow 2).sub h) continuous_const,
    mass_sub T cw (ck.pow 2) h,mass_const,mass_smul T w (2*m) k,mean] at e
  change 0 ≤ mass T w (k^2) - m^2 * length T w
  linarith only [e]

theorem shifted_bound (hm : m ≠ 0) (mean : mass T w k = m * length T w)
    (ha : 2*a ≤ m^2) :
    length T w * m^2 * (m^2 * factor T w k m / 2 - a)^2 ≤
      mass T w (fun u => f u ^ 2) - 2*a * mass T w (fun u => k u*f u) +
        a^2 * mass T w (fun u => k u^2) := by
  rw [←c.shifted_square]
  apply le_trans _ (c.quantitative_square hm ha mean)
  have e : effective T w k m a = |m| * (m^2*factor T w k m/2-a) := by
    have hp := c.length_pos
    unfold effective level factor
    rw [sq_abs, pow_succ _ 2, sq_abs]
    field_simp
    ring
  rw [e, mul_pow,sq_abs,mul_assoc]

end Slice

end LengthGrowth.Turning

namespace LengthGrowth.Turning

/-- One half of the family of quadratic inequalities already controls
all downward excursions of the length rate. -/
theorem optimise {J V W : ℝ} (hv : 0 ≤ V)
    (h : ∀ r : ℝ, r ≤ 0 → 2*r*J - r^2*V ≤ W) : -Real.sqrt (V*W) ≤ J := by
  by_cases hj : 0 ≤ J
  · exact le_trans (neg_nonpos.mpr (Real.sqrt_nonneg _)) hj
  have j := lt_of_not_ge hj
  rcases hv.eq_or_lt with he|ht
  · have hw := h 0 le_rfl
    have h0 : 0 ≤ W := by simpa using hw
    have hn := h ((W+1)/(2*J)) (div_nonpos_of_nonneg_of_nonpos
      (by positivity) (by linarith))
    rw [←he,mul_zero,sub_zero,mul_right_comm 2 _ J,
      mul_div_cancel₀ _ (by linarith : 2*J ≠ 0)] at hn
    linarith
  have hn := h (J/V) (div_nonpos_of_nonpos_of_nonneg j.le hv)
  field_simp at hn
  apply neg_le.mp
  apply Real.le_sqrt_of_sq_le
  linarith

open LengthGrowth.ActualFlow

namespace Flow

variable (c : ForwardImmersion)

/-- The rate attained by constant curvature with the given length and turn,
multiplied by the quantitative curvature factor. -/
def benchmark (t : ℝ) := c.length t * mean c t^4 * gainFactor c t / 2

def variance (t : ℝ) := 2*c.energy t - mean c t^2*c.length t

theorem variance_nonneg (hf : c.IsNormalFEF) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ variance c t := by
  have h := (slice c ht).excess_energy (mean_id c hf ht)
  change 0 ≤ 2*((1/2)*mass c.period (speed (c.position t))
    (fun u => (curvature (c.position t) u)^2)) - mean c t^2*c.length t
  rw [←mul_assoc,show (2:ℝ)*(1/2) = 1 by norm_num,one_mul]
  exact h

theorem parabolas (hf : c.IsNormalFEF) (hn : turn c ≠ 0)
    {t a : ℝ} (ht : 0 ≤ t) (ha : 2*a ≤ mean c t^2) :
    2*a * (c.lengthRate t - benchmark c t) - a^2 * variance c t ≤
      c.dissipation t - correctedRate c t := by
  have hm : mean c t ≠ 0 := div_ne_zero hn (c.length_pos ht).ne'
  have h := (slice c ht).shifted_bound hm (mean_id c hf ht) ha
  have he : mass c.period (speed (c.position t)) (fun u => (curvature (c.position t) u)^2)
      = 2*c.energy t := by
    change _ = 2 * ((1/2)*mass _ _ _)
    rw [←mul_assoc,show (2:ℝ)*(1/2) = 1 by norm_num,one_mul]
    rfl
  rw [he] at h
  change c.length t * mean c t^2 * (mean c t^2 * gainFactor c t / 2 - a)^2 ≤
    c.dissipation t - 2*a*c.lengthRate t + a^2*(2*c.energy t) at h
  have hid : correctedRate c t = c.length t * mean c t ^ 6 * gainFactor c t^2 / 4 := by
    have hp := c.length_pos ht
    unfold correctedRate lower mean
    field_simp
  rw [hid]
  unfold benchmark variance
  linarith only [h]

/-- A circle-speed comparison with an explicit variance and dissipation error.
No smallness assumption and no sign assumption on L'. -/
theorem length_rate (hf : c.IsNormalFEF) (hn : turn c ≠ 0)
    {t : ℝ} (ht : 0 < t) :
    benchmark c t - Real.sqrt (variance c t * (c.dissipation t - correctedRate c t)) ≤
      deriv c.length t := by
  rw [(c.length_hasDerivAt_normal hf ht).deriv]
  have h := optimise (J := c.lengthRate t - benchmark c t)
    (W := c.dissipation t - correctedRate c t) (variance_nonneg c hf ht.le)
    (fun r hr => parabolas c hf hn ht.le (by linarith [sq_nonneg (mean c t)]))
  linarith only [h]

end Flow

end LengthGrowth.Turning

namespace LengthGrowth.Turning

open LengthGrowth.ActualFlow

namespace Flow

variable (c : ForwardImmersion)

theorem continuous_mean : ContinuousOn (mean c) (Ici 0) :=
  continuousOn_const.div c.length_continuousOn (fun _ ht => (c.length_pos ht).ne')

theorem continuous_variance : ContinuousOn (variance c) (Ici 0) :=
  (continuousOn_const.mul c.energy_continuousOn).sub
    (((continuous_mean c).pow 2).mul c.length_continuousOn)

theorem continuous_benchmark (hn : turn c ≠ 0) : ContinuousOn (benchmark c) (Ici 0) :=
  ((c.length_continuousOn.mul ((continuous_mean c).pow 4)).mul
    (factor_continuous c hn)).div_const 2

/-- The gain over the usual estimate comes twice, by subtracting the
constant-curvature energy and by subtracting the forced dissipation.
Integrate before optimizing, so this includes the initial endpoint. -/
theorem secant (hf : c.IsNormalFEF) (hn : turn c ≠ 0)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    (∫ x in s..t, benchmark c x) -
      Real.sqrt ((∫ x in s..t, variance c x) *
        (c.energy s - c.energy t - ∫ x in s..t, correctedRate c x)) ≤
      c.length t - c.length s := by
  have sub : Icc s t ⊆ Ici 0 := fun _ hx => hs.trans hx.1
  have I {p : ℝ → ℝ} (h : ContinuousOn p (Ici 0)) :
      IntervalIntegrable p volume s t := (h.mono sub).intervalIntegrable_of_Icc hst
  have hv : 0 ≤ ∫ x in s..t, variance c x :=
    intervalIntegral.integral_nonneg hst fun _ hx => variance_nonneg c hf (sub hx)
  have he : c.energy s - c.energy t = ∫ x in s..t, c.dissipation x := by
    linarith only [c.energy_add_integral_dissipation hf hs hst]
  rw [he,c.length_sub_eq_integral_lengthRate hf hs hst]
  have ild := I c.lengthRate_continuousOn
  have ib := I (continuous_benchmark c hn)
  have id := I c.dissipation_continuousOn
  have ic := I (corrected_continuous c hn)
  have iv := I (continuous_variance c)
  have opt := optimise (J := (∫ x in s..t, c.lengthRate x) - ∫ x in s..t, benchmark c x)
    (W := (∫ x in s..t, c.dissipation x) - ∫ x in s..t, correctedRate c x) hv
  suffices h : ∀ r : ℝ, r ≤ 0 →
      2*r*((∫ x in s..t, c.lengthRate x) - ∫ x in s..t, benchmark c x)
        - r^2*(∫ x in s..t, variance c x) ≤
        (∫ x in s..t, c.dissipation x) - ∫ x in s..t, correctedRate c x by
    linarith only [opt h]
  intro r hr
  have h := intervalIntegral.integral_mono_on hst
    (((ild.sub ib).const_mul (2*r)).sub (iv.const_mul (r^2))) (id.sub ic)
    (fun x hx => parabolas c hf hn (sub hx) (by linarith [sq_nonneg (mean c x)]))
  erw [intervalIntegral.integral_sub ((ild.sub ib).const_mul (2*r)) (iv.const_mul (r^2)),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub ild ib,intervalIntegral.integral_sub id ic] at h
  exact h

end Flow

end LengthGrowth.Turning

#print axioms LengthGrowth.Turning.material_slice
#print axioms LengthGrowth.Turning.geometric
#print axioms LengthGrowth.Turning.Flow.rate
#print axioms LengthGrowth.Turning.Flow.energy_derivative
#print axioms LengthGrowth.Turning.Flow.factor_continuous
#print axioms LengthGrowth.Turning.Flow.budget
#print axioms LengthGrowth.Turning.Flow.tail
#print axioms LengthGrowth.Turning.Flow.equality
#print axioms LengthGrowth.Turning.Flow.interval_rigidity
#print axioms LengthGrowth.Turning.Slice.shifted_bound
#print axioms LengthGrowth.Turning.Slice.excess_energy
#print axioms LengthGrowth.Turning.Flow.length_rate
#print axioms LengthGrowth.Turning.Flow.parabolas
#print axioms LengthGrowth.Turning.Flow.secant
