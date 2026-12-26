import SolitonClassification.NearMinimum.HalfCycleProfile

/-! # Diameter and stress limits allowing both signs at the turning point -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace NearMinimum

section
namespace Pure
open Ray

structure BranchFamily (L q c : ℝ) where
  p : ℕ → Branch L q c
  grows : Tendsto (fun n => (p n).n) atTop atTop

namespace BranchFamily

variable {L q c : ℝ} (f : BranchFamily L q c)

theorem scale : Tendsto (fun n => (f.p n).z.R) atTop atTop := by
  have b : Tendsto (fun n => ((f.p n).n : ℝ)*(cycle/2)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp f.grows).atTop_mul_const (_root_.half_pos cycle_pos)
  refine tendsto_atTop.2 fun H => ?_
  filter_upwards [b.eventually (eventually_ge_atTop (H^6 * upperMass))] with n h
  by_contra! v
  have e := (f.p n).range.2
  rw [Run.phaseScale,(f.p n).cycle_eq,add_sub_cancel_left] at e
  have z := (f.p n).z.pos
  have a := (div_lt_iff₀ (by positivity : 0 < (f.p n).z.R^6)).mp e
  have m : 0 < upperMass := lower_pos.trans ((f.p n).range.1.trans (f.p n).range.2)
  rw [mul_comm upperMass] at a
  exact (not_lt.mpr h) (a.trans_le (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ z.le v.le _) m.le))

end BranchFamily

end Pure

end

/-! ## The terminal point approaches the slow center -/

section
namespace Pure
open Ray

namespace BranchFamily

variable {L q c : ℝ} (f : BranchFamily L q c)

theorem bearing : Tendsto (fun n => (f.p n).z.β) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  obtain ⟨H,g⟩ := Run.uniform_angle L q c left_pos right_end e
  filter_upwards [f.scale.eventually (eventually_ge_atTop H)] with n h
  have a := g _ h _ (f.p n).times
  rw [(f.p n).angle,show π - (f.p n).z.β - π = -(f.p n).z.β by ring,abs_neg] at a
  rwa [Real.dist_eq,sub_zero]

theorem direction : Tendsto (fun n => unitDir (f.p n).z.β) atTop (𝓝 1) := by
  rw [← spin_zero]
  exact (spin_c.tendsto 0).comp f.bearing

theorem terminal : Tendsto (fun n => (f.p n).t) atTop (𝓝 center) := by
  have a : Tendsto (fun n => 1 - γ*(f.p n).t) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε e => ?_
    obtain ⟨H,g⟩ := Run.return_limit L q c (show 0 < ε/2 by positivity)
    filter_upwards [f.scale.eventually (eventually_ge_atTop H)] with n h
    have z := (f.p n).times
    have b := (Complex.abs_re_le_norm _).trans_lt (g _ h _ (show (f.p n).t ∈ Icc 0 endTime
      from ⟨left_pos.le.trans z.1,z.2.trans right_end.le⟩)).1
    rw [Complex.sub_re,Complex.re_ofReal_mul,(f.p n).horizontal,zero_sub,abs_neg,
      abs_mul,abs_of_pos (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (f.p n).z.east)] at b
    rw [Real.dist_eq,sub_zero]
    linarith only [b,mul_le_mul_of_nonneg_left (f.p n).z.east (abs_nonneg (1-γ*(f.p n).t))]
  have j := (a.const_sub 1).div_const γ
  rw [sub_zero] at j
  apply j.congr
  intro n
  simp [mul_div_cancel_left₀,γ_pos.ne']

end BranchFamily

end Pure

end

/-! ## The radial part at the scale of the diameter -/

section
namespace Pure
open Ray

namespace BranchFamily

variable {L q c : ℝ} (f : BranchFamily L q c)

theorem outbound :
    TendstoUniformlyOn (fun i => (f.p i).z.x.path (f.p i).z.R) (fun t : ℝ => (t:ℂ)) atTop
      (Icc 0 1) ∧
    TendstoUniformlyOn (fun i => (f.p i).z.x.force (f.p i).z.R) (fun _ => 0) atTop
      (Icc 0 1) := by
  have a := ((tendsto_pow_atTop (by decide : 3 ≠ 0)).comp f.scale).const_div_atTop (trackCost L)
  have d := ((tendsto_pow_atTop (by decide : 4 ≠ 0)).comp f.scale).const_div_atTop 2
  have c : Tendsto (fun i => trackCost L/(f.p i).z.R^3 + |(f.p i).z.β|) atTop (𝓝 0) := by
    simpa using a.add f.bearing.abs
  constructor <;> rw [Metric.tendstoUniformlyOn_iff] <;> intro ε e
  · filter_upwards [c.eventually (gt_mem_nhds e)] with i k
    intro y j
    rw [dist_comm,dist_eq_norm]
    refine lt_of_le_of_lt ((norm_sub_le_norm_sub_add_norm_sub _
      ((y:ℂ)*unitDir (f.p i).z.β) _).trans (add_le_add ((f.p i).z.outward_pos j) ?_)) k
    nth_rw 2 [← mul_one (y:ℂ)]
    rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg j.1]
    apply (mul_le_of_le_one_left (norm_nonneg _) j.2).trans
    simpa only [show unitDir 0 = 1 from spin_zero,sub_zero] using unit_dist (f.p i).z.β 0
  · filter_upwards [d.eventually (gt_mem_nhds e),f.scale.eventually
      (eventually_ge_atTop (initialCost L))] with i k t
    intro y j
    rw [dist_zero_left]
    exact ((f.p i).z.outward_force t j).trans_lt k

end BranchFamily

end Pure

end

/-! ## Locate a maximum in the first half -/

section
namespace Pure
open Ray

namespace Branch

variable {L q c : ℝ} (p : Branch L q c)

theorem half_peak : ∃ s ∈ Icc 0 p.half, p.profile.H = ‖p.z.x.S s‖ := by
  have g : Function.Periodic p.z.x.S p.length := fun s => (p.closes s).2.2
  obtain ⟨s,i,e⟩ := g.exists_mem_Ico p.length_pos p.profile.o 0
  rw [p.peak_eq,e]
  rcases le_total s p.half with b|b
  · exact ⟨s,⟨i.1,b⟩,rfl⟩
  have u : s < 0 + 2*p.half := i.2
  refine ⟨p.length-s,⟨by unfold length; linarith,by unfold length;linarith⟩,?_⟩
  simp [(p.mirror s).2.2]

theorem peak_point : ∃ u ∈ Icc 0 (1+p.t),
    p.profile.H/p.z.R^6 = ‖p.z.x.force p.z.R u‖ := by
  obtain ⟨s,i,e⟩ := p.half_peak
  have r := p.z.pos
  refine ⟨s/p.z.R^3,⟨div_nonneg i.1 (by positivity),?_⟩,?_⟩
  · rw [div_le_iff₀ (by positivity : 0 < p.z.R^3),mul_comm]
    exact i.2
  rw [Shot.force,mul_div_cancel₀ _ (by positivity : p.z.R^3 ≠ 0),
    norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos r,e]

theorem wave_lower : ‖p.z.motion.W p.t‖ ≤ p.profile.H/p.z.R^6 := by
  rw [Run.motionW,Shot.force,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p.z.pos]
  exact div_le_div_of_nonneg_right (p.peak_le _) (pow_nonneg p.z.pos.le _)

end Branch

end Pure

end

/-! ## Stress asymptotics for either parity -/

section
namespace Pure
open Ray

namespace BranchFamily

variable {L q c : ℝ} (f : BranchFamily L q c)

theorem return_norm :
    TendstoUniformlyOn (fun n => (f.p n).z.motion.w) waveHeight atTop (Icc 0 endTime) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε e
  obtain ⟨H,b⟩ := Run.return_limit L q c e
  filter_upwards [f.scale.eventually (eventually_ge_atTop H)] with n h
  intro t i
  have j := (b _ h _ i).2
  rw [← sub_neg_eq_add] at j
  have w := (abs_norm_sub_norm_le _ _).trans_lt j
  rw [norm_neg,norm_mul,unit_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (height_nn i)] at w
  rw [dist_comm,Real.dist_eq]
  exact w

theorem last_stress : Tendsto (fun n => ‖(f.p n).z.motion.W (f.p n).t‖) atTop
    (𝓝 topHeight) := by
  have g : Continuous waveHeight := by unfold waveHeight;fun_prop
  have r := (g.tendsto center).comp f.terminal
  rw [height_mid] at r
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  have u : 0 < ε/2 := by positivity
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp f.return_norm _ u,
    Metric.tendsto_nhds.mp r _ u] with n h j
  have z := (f.p n).times
  have a := h (f.p n).t ⟨left_pos.le.trans z.1,z.2.trans right_end.le⟩
  rw [dist_comm] at a
  exact (dist_triangle _ (waveHeight (f.p n).t) _).trans_lt ((add_lt_add a j).trans_eq
    (add_halves ε))

theorem peak_ratio : Tendsto (fun n => (f.p n).profile.H/(f.p n).z.R^6)
    atTop (𝓝 topHeight) := by
  apply tendsto_order.mpr
  constructor
  · intro b i
    filter_upwards [f.last_stress.eventually (lt_mem_nhds i)] with n h
    exact h.trans_le (f.p n).wave_lower
  intro b i
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp f.return_norm _ (sub_pos.mpr i),
    Metric.tendstoUniformlyOn_iff.mp f.outbound.2 b (top_pos.trans i)] with n h g
  obtain ⟨u,j,w⟩ := (f.p n).peak_point
  rw [w]
  rcases le_total u 1 with l|l
  · simpa only [dist_zero_left] using g u ⟨j.1,l⟩
  have a : u-1 ∈ Icc 0 endTime :=
    ⟨sub_nonneg.mpr l,by linarith only [j.2,(f.p n).times.2,right_end]⟩
  have d := h _ a
  rw [dist_comm,Real.dist_eq,Motion.w,Run.motionW,add_sub_cancel] at d
  linarith only [(abs_lt.mp d).2,height_le (u-1)]

end BranchFamily

end Pure

end

/-! ## The leading amplitude and length in the half-cycle construction -/

section
namespace Pure
open Ray

namespace BranchFamily

variable {L q c : ℝ} (f : BranchFamily L q c)

theorem radius_cubed : Tendsto (fun n => (f.p n).z.R^3) atTop atTop :=
  (tendsto_pow_atTop (by decide : 3 ≠ 0)).comp f.scale

theorem amplitude : Tendsto (fun n => (f.p n).profile.A/(f.p n).z.R^3)
    atTop (𝓝 (1/√(3*γ))) := by
  have b := f.peak_ratio.sqrt
  rw [topHeight,Real.sqrt_div zero_le_one,Real.sqrt_one] at b
  apply b.congr
  intro n
  have p := (f.p n).z.pos
  rw [Real.sqrt_div (f.p n).profile.Hp.le,← (f.p n).profile.A_sq,
    Real.sqrt_sq (f.p n).profile.Ap.le,show (f.p n).z.R^6 = ((f.p n).z.R^3)^2 by ring,
    Real.sqrt_sq (by positivity)]

theorem large_A : Tendsto (fun n => (f.p n).profile.A) atTop atTop := by
  have h := γ_pos
  refine (f.radius_cubed.atTop_mul_pos (by positivity) f.amplitude).congr ?_
  intro n
  exact mul_div_cancel₀ _ (pow_ne_zero _ (f.p n).z.pos.ne')

theorem travel_time : Tendsto (fun n => (f.p n).length/(f.p n).z.R^3)
    atTop (𝓝 (2*(1+Ray.center))) := by
  apply ((f.terminal.const_add 1).const_mul 2).congr
  intro n
  have := (f.p n).z.pos
  unfold Branch.length Branch.half Run.time
  field_simp

theorem length_limit : Tendsto (fun n => (f.p n).profile.length) atTop (𝓝 diameterLength) := by
  have h := γ_pos
  have u := f.travel_time.div f.amplitude (by positivity)
  rw [show 2*(1+Ray.center)/(1/√(3*γ)) = diameterLength by
    unfold Ray.center diameterLength
    field_simp] at u
  apply u.congr
  intro n
  change _ = (f.p n).length / (f.p n).profile.A
  exact div_div_div_cancel_right₀ (pow_ne_zero 3 (f.p n).z.pos.ne') _ _

end BranchFamily

end Pure

end

end NearMinimum

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.NearMinimum.Pure.BranchFamily.scale
#print axioms ClosedSimilarity.Limits.NearMinimum.Pure.BranchFamily.terminal
#print axioms ClosedSimilarity.Limits.NearMinimum.Pure.BranchFamily.outbound
#print axioms ClosedSimilarity.Limits.NearMinimum.Pure.Branch.wave_lower
#print axioms ClosedSimilarity.Limits.NearMinimum.Pure.BranchFamily.peak_ratio
#print axioms ClosedSimilarity.Limits.NearMinimum.Pure.BranchFamily.amplitude
#print axioms ClosedSimilarity.Limits.NearMinimum.Pure.BranchFamily.length_limit
