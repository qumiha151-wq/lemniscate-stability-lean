import SolitonClassification.Spiral.ShootingLimits
import SolitonClassification.Ray.DiameterLength
import SolitonClassification.Ray.CentreMass

/-! # Maximum stress, diameter length and shooting index in peak units -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Spiral

section
variable {L A q K t r s B : ℝ} {z : ℕ → Arc L A q K} {p : Vector4}
open ClosedSimilarity.Limits.Spiral.Frame (mag root lengthSq drop impact drift)

variable {C D : ℝ}

open ClosedSimilarity.Limits.Spiral.Frame (gate Band Budget)

open Ray (endTime waveHeight)
variable {T : ℝ}

variable {w : Arc L A q K} {y : ℕ → ℝ}
open Ray (density)

open Ray (leftTime rightTime center left_pos left_right right_end left_center center_right)

variable {a b : ℝ}

variable {U V : ℝ} {n : ℕ}

open Ray (topHeight)
variable {d : Family L A q K a b}

namespace Trip
variable (h : Trip L A q K a b n)
def duration := h.arc.time h.t
def profile : Profile := h.half.shape (Or.inr rfl)
theorem period : h.profile.c.period = 2*h.duration := rfl
theorem duration_pos : 0<h.duration := h.half.length_pos

theorem position (s : ℝ) : h.profile.X s = vec h.arc.x s := by
  unfold profile
  apply Complex.ext
  · rw [(h.half.project (Or.inr rfl) _).1]
    simp [point,profileX,vec,dir,Ray.unitDir]
  · rw [(h.half.project (Or.inr rfl) _).2]
    simp [point,profileY,vec,dir,Ray.unitDir]

theorem stress_eq (s : ℝ) : Radius.stress h.profile.c s = ‖stress h.arc.x s‖ := by
  rw [stress,norm_mul,dir_norm,mul_one,Complex.norm_def,Complex.normSq_apply]
  change √((h.arc.x.k s^2/2)^2+h.arc.x.v s^2)=_
  congr 1
  rw [← Complex.ofReal_pow, ← Complex.ofReal_ofNat, ← Complex.ofReal_div]
  simp only [Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,Complex.mul_re,
    Complex.mul_im,Complex.I_re,Complex.I_im]
  ring

theorem mirror (s : ℝ) :
    stress h.arc.x (2*h.duration-s)=stress h.arc.x s := by
  rw [duration,stress,stress,(h.half.finish.symmetry s).1,(h.half.finish.symmetry s).2.1,
    dir,dir,h.half.finish.even_angle]
  simp

theorem half_peak : ∃ s ∈ Icc 0 h.duration, h.profile.H = ‖stress h.arc.x s‖ := by
  have g : Function.Periodic (Radius.stress h.profile.c) h.profile.c.period := by
    intro s
    unfold Radius.stress
    rw [h.profile.c.periodic_k s,h.profile.c.periodic_v s]
  obtain ⟨s,i,e⟩ := g.exists_mem_Ico h.profile.c.period_pos h.profile.o 0
  rw [Profile.H,e,h.stress_eq]
  rcases le_total s h.duration with l|l
  · exact ⟨s,⟨i.1,l⟩,rfl⟩
  have u : s < 0+2*h.duration := i.2
  exact ⟨2*h.duration-s,⟨by linarith only [u],by linarith only [l]⟩,by rw [h.mirror]⟩

theorem peak_point : ∃ u ∈ Icc 0 (1+h.t),
    h.profile.H/h.arc.R^6 = ‖h.arc.force u‖ := by
  obtain ⟨s,i,e⟩ := h.half_peak
  have r := h.arc.pos
  refine ⟨s/h.arc.R^3,⟨div_nonneg i.1 (by positivity),?_⟩,?_⟩
  · rw [div_le_iff₀ (by positivity : 0 < h.arc.R^3),mul_comm]
    exact i.2
  rw [Arc.force,mul_div_cancel₀ _ (by positivity : h.arc.R^3 ≠ 0),
    norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos r,e]

theorem wave_lower : ‖h.arc.motion.W h.t‖ ≤ h.profile.H/h.arc.R^6 := by
  rw [Arc.motionW,Arc.force,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h.arc.pos,
    ← h.stress_eq]
  exact div_le_div_of_nonneg_right (h.profile.peak _) (pow_nonneg h.arc.pos.le _)

end Trip

end

/-! ## Convergence of the terminal stress and the global peak -/

section
variable {L A q K t r s B : ℝ} {z : ℕ → Arc L A q K} {p : Vector4}
open ClosedSimilarity.Limits.Spiral.Frame (mag root lengthSq drop impact drift)

variable {C D : ℝ}

open ClosedSimilarity.Limits.Spiral.Frame (gate Band Budget)

open Ray (endTime waveHeight)
variable {T : ℝ}

variable {w : Arc L A q K} {y : ℕ → ℝ}
open Ray (density)

open Ray (leftTime rightTime center left_pos left_right right_end left_center center_right)

variable {a b : ℝ}

variable {U V : ℝ} {n : ℕ}

open Ray (topHeight)
variable {d : Family L A q K a b}

namespace Family
variable (d : Family L A q K a b)

def profile (i : ℕ) := (d.trip i).profile

theorem last_stress :
    Tendsto (fun i => (d.arc i).motion.W (d.time i)) atTop (𝓝 (-↑topHeight : ℂ)) := by
  obtain ⟨_,g,_⟩ := d.inlet
  have h := (d.far g).return_pair (Ioo_subset_Icc_self (inside center_mem)) d.center_time
  rw [Ray.height_mid] at h
  exact (continuous_snd.tendsto _).comp h

theorem last_mag :
    Tendsto (fun i => ‖(d.arc i).motion.W (d.time i)‖) atTop (𝓝 topHeight) := by
  simpa only [norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Ray.top_pos]
    using d.last_stress.norm

theorem return_norm :
    TendstoUniformlyOn (fun n => (d.arc n).motion.w) waveHeight atTop (Icc 0 endTime) := by
  obtain ⟨_,g,_⟩ := d.inlet
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε e
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (d.far g).pair_uniform ε e] with n c
  intro t i
  have r := c _ i
  rw [Prod.dist_eq] at r
  have f := (abs_norm_sub_norm_le _ _).trans_lt
    (show ‖-(waveHeight t:ℂ)-(d.arc n).motion.W t‖ < ε from
      by rw [← dist_eq_norm]; exact (max_lt_iff.mp r).2)
  rw [norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Ray.height_nn i)] at f
  rw [Real.dist_eq]
  exact f

theorem peak_ratio : Tendsto (fun n => (d.profile n).H/(d.arc n).R^6)
    atTop (𝓝 topHeight) := by
  obtain ⟨_,g,_⟩ := d.inlet
  apply tendsto_order.mpr
  constructor
  · intro b i
    filter_upwards [d.last_mag.eventually (lt_mem_nhds i)] with n h
    exact h.trans_le (d.trip n).wave_lower
  intro b i
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp d.return_norm _ (sub_pos.mpr i),
    Metric.tendstoUniformlyOn_iff.mp (d.far g).no_stress _ (Ray.top_pos.trans i)] with n h m
  obtain ⟨u,j,w⟩ := (d.trip n).peak_point
  change (d.trip n).profile.H/(d.trip n).arc.R^6 < b
  rw [w]
  rcases le_total u 1 with l|l
  · simpa only [dist_zero_left,arc] using m u ⟨j.1,l⟩
  have v : u-1 ∈ Icc 0 endTime :=
    ⟨sub_nonneg.mpr l,by linarith only [j.2,(d.trip n).window.2,right_end]⟩
  have k := h _ v
  rw [dist_comm,Real.dist_eq,Motion.w,Arc.motionW,add_sub_cancel] at k
  change ‖(d.arc n).force u‖ < b
  linarith only [(abs_lt.mp k).2,Ray.height_le (u-1)]

end Family

end

/-! ## Asymptotic length and shooting index in peak stress units -/

section
variable {L A q K t r s B : ℝ} {z : ℕ → Arc L A q K} {p : Vector4}
open ClosedSimilarity.Limits.Spiral.Frame (mag root lengthSq drop impact drift)

variable {C D : ℝ}

open ClosedSimilarity.Limits.Spiral.Frame (gate Band Budget)

open Ray (endTime waveHeight)
variable {T : ℝ}

variable {w : Arc L A q K} {y : ℕ → ℝ}
open Ray (density)

open Ray (leftTime rightTime center left_pos left_right right_end left_center center_right)

variable {a b : ℝ}

variable {U V : ℝ} {n : ℕ}

open Ray (topHeight)
variable {d : Family L A q K a b}

namespace Family
variable (d : Family L A q K a b)

theorem amplitude : Tendsto (fun i => (d.profile i).A/(d.arc i).R^3)
    atTop (𝓝 (1/√(3*γ))) := by
  have b := d.peak_ratio.sqrt
  rw [topHeight,Real.sqrt_div zero_le_one,Real.sqrt_one] at b
  apply b.congr
  intro n
  have p := (d.arc n).pos
  rw [Real.sqrt_div (d.profile n).Hp.le,← (d.profile n).A_sq,
    Real.sqrt_sq (d.profile n).Ap.le,show (d.arc n).R^6 = ((d.arc n).R^3)^2 by ring,
    Real.sqrt_sq (by positivity)]

theorem large_A : Tendsto (fun n => (d.profile n).A) atTop atTop := by
  have h := γ_pos
  have t := (tendsto_pow_atTop (by decide : 3≠0)).comp d.radius
  refine (t.atTop_mul_pos (by positivity) d.amplitude).congr ?_
  intro n
  exact mul_div_cancel₀ _ (pow_ne_zero _ (d.arc n).pos.ne')

theorem large_H : Tendsto (fun n => (d.profile n).H) atTop atTop := by
  apply ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp d.large_A).congr
  exact fun n => (d.profile n).A_sq

theorem period : Tendsto (fun i => (d.profile i).c.period/(d.arc i).R^3)
    atTop (𝓝 (2*(1+Ray.center))) := by
  apply ((d.center_time.const_add 1).const_mul 2).congr
  intro n
  have := (d.arc n).pos
  change 2*(1+d.time n)=2*((d.arc n).R^3*(1+d.time n))/(d.arc n).R^3
  field_simp

theorem length_limit : Tendsto (fun n => (d.profile n).length) atTop (𝓝 Ray.diameterLength) := by
  have h := γ_pos
  have u := d.period.div d.amplitude (by positivity)
  rw [show 2*(1+Ray.center)/(1/√(3*γ)) = Ray.diameterLength by
    unfold Ray.center Ray.diameterLength
    field_simp] at u
  apply u.congr
  intro n
  exact div_div_div_cancel_right₀ (pow_ne_zero 3 (d.arc n).pos.ne') _ _

/-- The phase index is converted into a geometric count separately. -/
theorem labels : Tendsto (fun i => 2*((d.label i:ℝ)+1)/(d.profile i).H)
    atTop (𝓝 kappaStar) := by
  have h := (((d.phase.const_mul 4).div_const cycle).div d.peak_ratio Ray.top_pos.ne')
  rw [Ray.mass_in_stress_units] at h
  apply h.congr
  intro i
  have c := cycle_pos
  have r := (d.arc i).pos
  have v := (d.profile i).Hp
  simp only [Pi.div_apply,goal]
  field_simp
  ring

end Family

end

end Spiral

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Spiral.Trip.position
#print axioms ClosedSimilarity.Limits.Spiral.Trip.peak_point
#print axioms ClosedSimilarity.Limits.Spiral.Trip.wave_lower
#print axioms ClosedSimilarity.Limits.Spiral.Family.last_stress
#print axioms ClosedSimilarity.Limits.Spiral.Family.peak_ratio
#print axioms ClosedSimilarity.Limits.Spiral.Family.large_A
#print axioms ClosedSimilarity.Limits.Spiral.Family.length_limit
#print axioms ClosedSimilarity.Limits.Spiral.Family.labels
