import SolitonClassification.FrozenStressTail
import SolitonClassification.FrozenTailSigns
import SolitonClassification.FrozenEscapeAmplitude
import Mathlib.Topology.MetricSpace.Cauchy

/-! The outgoing limit of an actual frozen polynomial orbit, starting at
an arbitrary section. No symmetry condition at time zero is used. -/
noncomputable section
open Filter Set
open scoped Topology
namespace ClosedSimilarity.FrozenStress.Orbit

variable (z : Orbit)

private structure Outgoing (s : ℝ) : Prop where
  radial : 11 < -z.radial s
  cap : -z.radial s ≤ z.amplitude s
  pos : 0 < z.amplitude s
  height : |z.H s + z.radial s| ≤ 0.143
  impact : |z.rawI s - z.J s| ≤ 0.472 / z.amplitude s
  speed : 0.28 ≤ deriv z.H s
  error : |deriv z.J s| ≤ 0.77 / z.amplitude s^2

private theorem outgoing_of_large {s : ℝ} (big : 11 < -z.radial s) : z.Outgoing s := by
  have nonneg : 0 ≤ z.amplitude s := Real.sqrt_nonneg _
  have cap : -z.radial s ≤ z.amplitude s := by
    nlinarith only [nonneg, z.stress_unit s, sq_nonneg (z.transverse s)]
  have pos : 0 < z.amplitude s := by linarith only [big,cap]
  have rates := z.normalized_rates s pos
  have rootpos := rates.pos
  have rsq : z.root s^2 = z.amplitude s := Real.sq_sqrt pos.le
  have rb : 3.31 < z.root s := by nlinarith only [rootpos,rsq,big,cap]
  have cube := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3.31) rb.le 3
  have fourth : z.root s^4 = z.amplitude s^2 := by rw [← rsq]; ring
  have along : z.root s^2 * z.along s = z.radial s := by
    rw [rsq,Orbit.along]; field_simp [pos.ne']
  obtain ⟨dJ,dH⟩ := z.corrector_rates_bounded s pos
  refine ⟨big,cap,pos,?_,?_,?_,by simpa only [fourth] using dJ.le⟩
  · change |-(z.root s^2 * z.along s) - _/z.root s + z.radial s| ≤ _
    rw [along,show ∀ x y : ℝ, -x-y+x = -y by intros; ring,abs_neg,abs_div,abs_of_pos rootpos]
    apply (div_le_iff₀ rootpos).mpr
    linarith only [chi_bound rates.oscillator rates.unit, rb]
  · change |z.root s*z.across s - (z.root s*z.across s - _/z.root s^2)| ≤ _
    rw [sub_sub_cancel,abs_div,rsq,abs_of_pos pos]
    exact div_le_div_of_nonneg_right (psi_bound rates.oscillator rates.unit) pos.le
  · have small : 1.66 / z.root s^3 ≤ 0.05 :=
      (div_le_iff₀ (pow_pos rootpos 3)).mpr (by norm_num at cube; linarith only [cube])
    have lower : -(1.66 / z.root s^3) < deriv z.H s - (1+z.along s^2)/3 :=
      (abs_lt.mp dH).1
    linarith only [lower,small,sq_nonneg (z.along s)]

private theorem outgoing_from {S t : ℝ} (big : 11 < -z.radial S) (st : S ≤ t) :
    z.Outgoing t :=
  z.outgoing_of_large (big.trans_le (neg_le_neg (z.radial_antitone st)))

/-- A quantitative comparison starting at any point beyond the radial threshold. -/
theorem unstable_drift {S t : ℝ} (big : 11 < -z.radial S) (st : S ≤ t) :
    |z.J t-z.J S| ≤ 0.77 / (0.28 * (z.H S - 0.143)) := by
  have data (x : ℝ) (hx : S ≤ x) := z.outgoing_from big hx
  apply corrected_tail (h := z.H) (A := z.amplitude) st (by norm_num) (by norm_num)
    (fun x hx => (z.corrected_outgoing_rate x (data x hx.1).pos).continuousAt.continuousWithinAt)
    (fun x hx => (z.corrected_impact_rate x (data x hx.1).pos).continuousAt.continuousWithinAt)
    (fun x hx => by
      have d := data x hx.1
      linarith only [d.radial,(abs_le.mp d.height).1])
  intro x hx
  have d := data x hx.1.le
  exact ⟨(z.corrected_outgoing_rate x d.pos).differentiableAt,
    (z.corrected_impact_rate x d.pos).differentiableAt,d.speed,d.error,
    by linarith only [d.cap,(abs_le.mp d.height).2]⟩

private theorem unstable_height {S : ℝ} (big : 11 < -z.radial S) :
    Tendsto z.H atTop atTop := by
  have diff (x : ℝ) (hx : S ≤ x) : DifferentiableAt ℝ z.H x :=
    (z.corrected_outgoing_rate x (z.outgoing_from big hx).pos).differentiableAt
  have growth (x : ℝ) (hx : S ≤ x) : 0.28 * (x-S) ≤ z.H x - z.H S := by
    apply (convex_Ici S).mul_sub_le_image_sub_of_le_deriv
      (fun y hy => (diff y hy).continuousAt.continuousWithinAt)
      (fun y hy => (diff y (interior_subset hy)).differentiableWithinAt)
      (fun y hy => (z.outgoing_from big (interior_subset hy)).speed)
      S (mem_Ici.mpr le_rfl) x (mem_Ici.mpr hx) hx
  apply tendsto_atTop.2
  intro R
  filter_upwards [eventually_ge_atTop S, eventually_ge_atTop (S+(R-z.H S)/0.28)] with x hx hR
  have small : (R-z.H S)/0.28 ≤ x-S := by linarith only [hR]
  have cmp := (div_le_iff₀ (by norm_num : (0:ℝ) < 0.28)).mp small
  linarith only [growth x hx,cmp]

private theorem unstable_impact {S : ℝ} (big : 11 < -z.radial S) :
    ∃ C : ℝ, Tendsto z.J atTop (𝓝 C) := by
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff'.mpr
  intro ε hε
  obtain ⟨T,hT,hH⟩ := ((eventually_ge_atTop S).and
    ((z.unstable_height big).eventually_gt_atTop (0.143+3/ε))).exists
  refine ⟨T,fun t ht => ?_⟩
  rw [Real.dist_eq]
  apply (z.unstable_drift (z.outgoing_from big hT).radial ht).trans_lt
  have den : 0 < 0.28 * (z.H T - 0.143) := by linarith only [hH,show 0 < 3/ε by positivity]
  apply (div_lt_iff₀ den).mpr
  have bound := (div_lt_iff₀ hε).mp (show 3/ε < z.H T-0.143 by linarith only [hH])
  linarith only [bound]

/-- A single finite certificate on any frozen orbit suffices for the signed
scattering limit. The physical transverse impact is B / √A, and the two
components of the unit stress tend to the negative radial direction. -/
theorem unstable_limit {S : ℝ} (big : 11 < -z.radial S)
    (lo : -0.76 < z.J S) (hi : z.J S < -0.73) :
    ∃ C ∈ Ioo (-1.02 : ℝ) (-0.47),
      Tendsto z.J atTop (𝓝 C) ∧ Tendsto z.rawI atTop (𝓝 C) ∧
      Tendsto (fun t => z.transverse t / Real.sqrt (z.amplitude t)) atTop (𝓝 C) ∧
      Tendsto (fun t => -z.radial t) atTop atTop ∧ Tendsto z.amplitude atTop atTop ∧
      Tendsto z.along atTop (𝓝 (-1)) ∧ Tendsto z.across atTop (𝓝 0) ∧
      ∀ t ≥ S, 11 < -z.radial t ∧ z.J t ∈ Ioo (-1.02 : ℝ) (-0.47) ∧
        z.rawI t < -0.42 ∧ |C-z.J t| ≤ 0.77 / (0.28 * (z.H t - 0.143)) := by
  have data (t : ℝ) (ht : S ≤ t) := z.outgoing_from big ht
  obtain ⟨C,hC⟩ := z.unstable_impact big
  have limit_error (t : ℝ) (ht : S ≤ t) : |C-z.J t| ≤ 0.77 / (0.28 * (z.H t - 0.143)) :=
    le_of_tendsto (hC.sub_const (z.J t)).abs
      ((eventually_ge_atTop t).mono fun _ hx => z.unstable_drift (data t ht).radial hx)
  have D : 10.7 < z.H S - 0.143 := by
    linarith only [big,(abs_le.mp (data S le_rfl).height).1]
  have budget : 0.77 / (0.28 * (z.H S - 0.143)) < 0.258 :=
    (div_lt_iff₀ (by linarith only [D])).mpr (by linarith only [D])
  have window (x : ℝ) (hx : |x-z.J S| ≤ 0.77 / (0.28 * (z.H S - 0.143))) :
      x ∈ Ioo (-1.02 : ℝ) (-0.47) := by
    obtain ⟨a,b⟩ := abs_lt.mp (hx.trans_lt budget)
    exact ⟨by linarith only [a,lo],by linarith only [b,hi]⟩
  have radial : Tendsto (fun t => -z.radial t) atTop atTop := by
    apply tendsto_atTop.2
    intro M
    filter_upwards [eventually_ge_atTop S,(z.unstable_height big).eventually_ge_atTop (M+1)]
      with t ht hm
    linarith only [hm,(abs_le.mp (data t ht).height).2]
  have amp : Tendsto z.amplitude atTop atTop := by
    apply tendsto_atTop.2
    intro M
    filter_upwards [eventually_ge_atTop S,radial.eventually_ge_atTop M] with t ht hm
    exact hm.trans (data t ht).cap
  have raw : Tendsto z.rawI atTop (𝓝 C) := by
    have err : Tendsto (fun t => z.rawI t - z.J t) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := (0.472 : ℝ))).div_atTop amp)
      filter_upwards [eventually_ge_atTop S] with t ht
      rw [Real.norm_eq_abs]
      exact (data t ht).impact
    simpa only [sub_add_cancel,zero_add] using err.add hC
  have phys : Tendsto (fun t => z.transverse t / Real.sqrt (z.amplitude t)) atTop (𝓝 C) := by
    apply raw.congr'
    filter_upwards [eventually_ge_atTop S] with t ht
    have pos := (data t ht).pos
    have rp := (z.normalized_rates t pos).pos
    have sq : z.root t ^ 2 = z.amplitude t := Real.sq_sqrt pos.le
    change z.root t * (z.transverse t / z.amplitude t) = z.transverse t / z.root t
    rw [← sq]
    field_simp [rp.ne']
  have across : Tendsto z.across atTop (𝓝 0) := by
    have rt : Tendsto z.root atTop atTop := Real.tendsto_sqrt_atTop.comp amp
    apply (raw.div_atTop rt).congr'
    filter_upwards [eventually_ge_atTop S] with t ht
    exact mul_div_cancel_left₀ _ (z.normalized_rates t (data t ht).pos).pos.ne'
  have along : Tendsto z.along atTop (𝓝 (-1)) := by
    have a : Tendsto (fun t => 1 - z.across t^2) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1:ℝ))).sub (across.pow 2)
    have b : Tendsto (fun t => -Real.sqrt (1 - z.across t^2)) atTop (𝓝 (-1)) := by
      simpa only [Function.comp_def,Real.sqrt_one] using ((Real.continuous_sqrt.tendsto 1).comp a).neg
    apply b.congr'
    filter_upwards [eventually_ge_atTop S] with t ht
    have d := data t ht
    have nonpos : z.along t ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith only [d.radial]) d.pos.le
    have unit := (z.normalized_rates t d.pos).unit
    rw [show 1 - z.across t ^ 2 = z.along t ^ 2 by linarith only [unit],
      Real.sqrt_sq_eq_abs,abs_of_nonpos nonpos,neg_neg]
  refine ⟨C,window C (limit_error S le_rfl),hC,raw,phys,radial,amp,along,across,?_⟩
  intro t ht
  have d := data t ht
  have rangeJ := window _ (z.unstable_drift big ht)
  have tiny : 0.472 / z.amplitude t < 0.05 :=
    (div_lt_iff₀ d.pos).mpr (by linarith only [d.radial,d.cap])
  exact ⟨d.radial,rangeJ,by linarith only [(abs_le.mp d.impact).2,rangeJ.2,tiny],limit_error t ht⟩

end ClosedSimilarity.FrozenStress.Orbit

#print axioms ClosedSimilarity.FrozenStress.Orbit.unstable_drift
#print axioms ClosedSimilarity.FrozenStress.Orbit.unstable_limit

namespace ClosedSimilarity.FrozenStress.Orbit

/-- Radial escape alone gives convergence of the transverse impact and
the normalized stress. No bounds on the corrected impact are needed. -/
theorem unstable_convergence (z : Orbit) {S : ℝ} (big : 11 < -z.radial S) :
    ∃ C : ℝ, Tendsto z.rawI atTop (𝓝 C) ∧
      Tendsto (fun s => -z.radial s) atTop atTop ∧ Tendsto z.amplitude atTop atTop ∧
      Tendsto z.along atTop (𝓝 (-1)) ∧ Tendsto z.across atTop (𝓝 0) := by
  have data (t : ℝ) (ht : S ≤ t) := z.outgoing_from big ht
  obtain ⟨C,hC⟩ := z.unstable_impact big
  have radial : Tendsto (fun t => -z.radial t) atTop atTop := by
    apply tendsto_atTop.2
    intro M
    filter_upwards [eventually_ge_atTop S,(z.unstable_height big).eventually_ge_atTop (M+1)]
      with t ht hm
    linarith only [hm,(abs_le.mp (data t ht).height).2]
  have amp : Tendsto z.amplitude atTop atTop := by
    apply tendsto_atTop.2
    intro M
    filter_upwards [eventually_ge_atTop S,radial.eventually_ge_atTop M] with t ht hm
    exact hm.trans (data t ht).cap
  have raw : Tendsto z.rawI atTop (𝓝 C) := by
    have err : Tendsto (fun t => z.rawI t - z.J t) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := (0.472 : ℝ))).div_atTop amp)
      filter_upwards [eventually_ge_atTop S] with t ht
      rw [Real.norm_eq_abs]
      exact (data t ht).impact
    simpa only [sub_add_cancel,zero_add] using err.add hC
  have across : Tendsto z.across atTop (𝓝 0) := by
    have rt : Tendsto z.root atTop atTop := Real.tendsto_sqrt_atTop.comp amp
    apply (raw.div_atTop rt).congr'
    filter_upwards [eventually_ge_atTop S] with t ht
    exact mul_div_cancel_left₀ _ (z.normalized_rates t (data t ht).pos).pos.ne'
  have along : Tendsto z.along atTop (𝓝 (-1)) := by
    have a : Tendsto (fun t => 1 - z.across t^2) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1:ℝ))).sub (across.pow 2)
    have b : Tendsto (fun t => -Real.sqrt (1 - z.across t^2)) atTop (𝓝 (-1)) := by
      simpa only [Function.comp_def,Real.sqrt_one] using ((Real.continuous_sqrt.tendsto 1).comp a).neg
    apply b.congr'
    filter_upwards [eventually_ge_atTop S] with t ht
    have d := data t ht
    have nonpos : z.along t ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith only [d.radial]) d.pos.le
    have unit := (z.normalized_rates t d.pos).unit
    rw [show 1 - z.across t ^ 2 = z.along t ^ 2 by linarith only [unit],
      Real.sqrt_sq_eq_abs,abs_of_nonpos nonpos,neg_neg]
  exact ⟨C,raw,radial,amp,along,across⟩

end ClosedSimilarity.FrozenStress.Orbit
#print axioms ClosedSimilarity.FrozenStress.Orbit.unstable_convergence
