import SolitonClassification.Excess.OrientedCharts
import SolitonClassification.Limits.MinimumPeriod
import SolitonClassification.Limits.RadialTangent
import SolitonClassification.Limits.GeneratorLimit
import SolitonClassification.Limits.StressIntegrals

/-! # Radial entries and matching on both sides of the unique limiting diameter -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Excess

section

open Spiral Spiral.Frame
open Ray (waveHeight endTime)
variable {p : Profile} {e s t a b u r : ℝ} {v : Vector4}

variable {P : ℕ → Profile} {Y W : ℝ → ℂ} {φ : ℕ → ℕ}

structure Short (P : ℕ → Profile) (Y W : ℝ → ℂ) : Prop where
  conv : Convergence (fun n => (P n).slow) Y W
  length : Tendsto (fun n => (P n).length) atTop (𝓝 minLength)

theorem cpos : 0<Ray.center := Ray.left_pos.trans Ray.left_center
theorem cend : Ray.center<endTime := Ray.center_right.trans Ray.right_end

theorem parameter_focus (e t : ℝ) :
    Tendsto (fun n : ℕ × ℝ => (n.1,parameter e n.2)) (focus t) (focus (parameter e t)) :=
  tendsto_fst.prodMk (((parameter_c e).tendsto t).comp tendsto_snd)

namespace Short
variable (g : Short P Y W)
include g

theorem sub (h : Tendsto φ atTop atTop) : Short (P ∘ φ) Y W :=
  ⟨g.conv.reindex h,g.length.comp h⟩

theorem high : Tendsto (fun n => (P n).A) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp g.conv.high

theorem scale : Tendsto (fun n => unit (P n)^2) atTop (𝓝 0) := by
  have a := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp
    (g.high.const_mul_atTop D_pos)
  simpa only [Function.comp_def,zero_pow (by decide : 2≠0),unit] using
    (tendsto_inv_atTop_zero.comp a).pow 2

theorem dil : Tendsto (fun n => (P n).a) atTop (𝓝 1) := by
  have x := (Complex.continuous_re.tendsto _).comp g.conv.gen
  simpa only [Function.comp_def,Profile.slow,Profile.D,Complex.add_re,Complex.ofReal_re,
    Complex.mul_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,
    add_zero,Complex.one_re] using x

theorem vanish : Tendsto (fun n => (P n).b) atTop (𝓝 0) := by
  have x := (Complex.continuous_im.tendsto _).comp g.conv.gen
  simpa [Function.comp_def,Profile.slow,Profile.D] using x

theorem peak : ‖W 0‖=1 := (Profile.trace g.conv).peak

theorem straight : Straight Y W := (shortest_limit g.conv g.length).1
theorem back : recovery Y W := (shortest_limit g.conv g.length).2
theorem closed : ClosedTrace Y W minLength := Profile.closed_trace g.conv g.length

end Short

end

/-! ## Radial coordinates on the two sides of a maximum-stress traversal -/

section

open Spiral Spiral.Frame
open Ray (waveHeight endTime)
variable {p : Profile} {e s t a b u r : ℝ} {v : Vector4}

variable {P : ℕ → Profile} {Y W : ℝ → ℂ} {φ : ℕ → ℕ}

def adjustment (e : ℝ) := (e+1)/2*minLength

theorem radial_interval (h : e^2=1) (i : t∈Ioo (-1:ℝ) 0) :
    parameter e t+adjustment e ∈ Ioo halfTime (halfTime+2*D) := by
  have j := D_pos
  unfold parameter adjustment minLength
  rcases cases_sign h with rfl|rfl <;> constructor <;>
    linarith only [mul_lt_mul_of_pos_left i.1 j,mul_neg_of_pos_of_neg j i.2,j]

theorem radial_position (e : ℝ) (t : ℝ) :
    halfTime+D-(parameter e t+adjustment e)= -e*D*(1+t) := by
  unfold parameter adjustment minLength
  ring

namespace Short
variable (g : Short P Y W)
include g

theorem radial_pair (h : e^2=1) (i : s+adjustment e ∈ Ioo halfTime (halfTime+2*D)) :
    Y s=((halfTime+D-(s+adjustment e):ℝ):ℂ)*W 0 ∧ W s=0 := by
  have v := g.back _ (Ioo_subset_Icc_self i)
  rcases cases_sign h with rfl|rfl
  · rw [show adjustment 1=minLength by unfold adjustment;ring,
      g.closed.yp,g.closed.wp] at v
    simpa only [show adjustment 1=minLength by unfold adjustment;ring] using v
  · simpa [adjustment] using v

theorem radial_point (h : e^2=1) (i : t∈Ioo (-1:ℝ) 0) :
    Y (parameter e t)=((-e*D*(1+t):ℝ):ℂ)*W 0 := by
  rw [(g.radial_pair h (radial_interval h i)).1,radial_position e]

theorem radial_velocity (h : e^2=1) (i : t∈Ioo (-1:ℝ) 0) :
    Tendsto (fun n => (P n.1).slow.T (parameter e n.2)) (focus t) (𝓝 (-W 0)) := by
  let x := parameter e t
  have k : ∀ᶠ s in 𝓝 x, s+adjustment e ∈ Ioo halfTime (halfTime+2*D) :=
    (continuousAt_id.add_const _).eventually (isOpen_Ioo.mem_nhds (radial_interval h i))
  have b : HasDerivAt Y (-W 0) x := by
    have d := (((hasDerivAt_id' x).add_const (adjustment e)).const_sub
      (halfTime+D)).ofReal_comp.mul_const (W 0)
    rw [Complex.ofReal_neg,Complex.ofReal_one,neg_one_mul] at d
    exact d.congr_of_eventuallyEq (k.mono fun _ y => (g.radial_pair h y).1)
  have a : 0 < ‖Y x‖ := by
    rw [show x=parameter e t from rfl,g.radial_point h i,norm_mul,g.peak,mul_one,
      Complex.norm_real,Real.norm_eq_abs]
    have z : e≠0 := by intro w;rw [w] at h;norm_num at h
    have m : 0<1+t := by linarith only [i.1]
    exact abs_pos.mpr (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr z) D_pos.ne') m.ne')
  have l := g.conv.tangent_limit (k.mono fun _ y => (g.radial_pair h y).2) a
  rw [b.deriv] at l
  exact l.comp (parameter_focus e t)
end Short

end

/-! ## Position, stress and tangent in the frame of the initial radial segment -/

section

open Spiral Spiral.Frame
open Ray (waveHeight endTime)
variable {p : Profile} {e s t a b u r : ℝ} {v : Vector4}

variable {P : ℕ → Profile} {Y W : ℝ → ℂ} {φ : ℕ → ℕ}

theorem wave_time (h : e^2=1) (i : t∈Icc 0 endTime) :
    parameter e t∈Icc (-halfTime) halfTime := by
  have d : D*endTime=2*halfTime := by
    rw [Ray.endTime,←cross_duration]
    field_simp [γ_pos.ne']
  unfold parameter
  rcases cases_sign h with rfl|rfl <;> constructor <;>
    linarith only [mul_le_mul_of_nonneg_left i.2 D_pos.le,d,mul_nonneg D_pos.le i.1]

theorem first_position (e t : ℝ) : γ*parameter e t= -e*D*(1-γ*t) := by
  unfold parameter
  linear_combination -e*cross_duration

theorem first_weight (h : e^2=1) (t : ℝ) :
    1-(omega0*parameter e t)^2=D^2*waveHeight t := by
  have a : omega0*D=γ := by unfold D;linarith only [freq]
  have b : omega0*halfTime=1 := by rw [halfTime,mul_one_div,div_self omega0_pos.ne']
  rw [show omega0*parameter e t=e*(γ*t-1) by
    unfold parameter
    linear_combination e*t*a - e*b,mul_pow,h,D_sq,waveHeight]
  ring

namespace Short
variable (g : Short P Y W)
include g

theorem osc_pair (h : e^2=1) (i : t ∈ Icc 0 endTime) :
    Y (parameter e t)=((-e*D*(1-γ*t):ℝ):ℂ)*W 0 ∧
    W (parameter e t)=((D^2*waveHeight t:ℝ):ℂ)*W 0 := by
  have l := g.straight.2.2.2 _ (wave_time h i)
  rw [first_position,first_weight h] at l
  exact l

theorem position (h : e^2=1) (i : t ∈ Icc 0 endTime) :
    Tendsto (fun n => point (P n.1) e (W 0) n.2) (focus t) (𝓝 ((1-γ*t:ℝ):ℂ)) := by
  have w := ((g.conv.pos _).comp (parameter_focus e t))
  have q := ((w.const_mul (-(e:ℂ))).mul_const (conj (W 0))).div_const (D:ℂ)
  have v : W 0*conj (W 0)=1 := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,g.peak];simp
  have d := Complex.ofReal_ne_zero.mpr D_pos.ne'
  have a : (e:ℂ)^2=1 := by exact_mod_cast h
  have z : -(e:ℂ)*Y (parameter e t)*conj (W 0)/D=((1-γ*t:ℝ):ℂ) := by
    rw [(g.osc_pair h i).1]
    push_cast
    field_simp
    linear_combination (1-(γ:ℂ)*t)*(W 0*conj (W 0))*a+(1-(γ:ℂ)*t)*v
  rw [z] at q
  exact q

theorem stress (h : e^2=1) (i : t ∈ Icc 0 endTime) :
    Tendsto (fun n => layerStress (chart (P n.1) e h) n.2
      (tangent (P n.1) e (W 0) n.2)) (focus t) (𝓝 (-(waveHeight t:ℂ))) := by
  have w := (g.conv.stress _).comp (parameter_focus e t)
  have a := (w.neg.mul_const (conj (W 0))).div_const ((D:ℂ)^2)
  rw [(g.osc_pair h i).2,neg_mul,mul_assoc _ (W 0),Complex.mul_conj,
    Complex.normSq_eq_norm_sq,g.peak,one_pow,Complex.ofReal_one,mul_one,
    Complex.ofReal_mul,Complex.ofReal_pow,neg_div,mul_div_cancel_left₀ _
      (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr D_pos.ne'))] at a
  exact a.congr (fun n => (point_stress (P n.1) h (W 0) n.2).symm)
end Short

end

/-! ## Support convergence on the incoming radius and norm convergence on the wave -/

section

open Spiral Spiral.Frame
open Ray (waveHeight endTime)
variable {p : Profile} {e s t a b u r : ℝ} {v : Vector4}

variable {P : ℕ → Profile} {Y W : ℝ → ℂ} {φ : ℕ → ℕ}

namespace Short
variable (g : Short P Y W)
include g

theorem generator (t : ℝ) :
    Tendsto (fun n : ℕ × ℝ => (P n.1).D) (focus t) (𝓝 1) := g.conv.gen.comp tendsto_fst

theorem radial_support (h : e^2=1) (i : t∈Ioo (-1:ℝ) 0) :
    Tendsto (fun n => loadVector (sample (P n.1) e n.2)) (focus t)
      (𝓝 ((1+t:ℝ):ℂ)) := by
  have f := ((g.generator t).mul ((g.conv.pos _).comp (parameter_focus e t))).mul
    ((Complex.continuous_conj.tendsto _).comp (g.radial_velocity h i))
  have b := f.const_mul ((e:ℂ)/D)
  have a : (e:ℂ)^2=1 := by exact_mod_cast h
  have c : W 0*conj (W 0)=1 := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,g.peak];simp
  have d := Complex.ofReal_ne_zero.mpr D_pos.ne'
  have j : (e:ℂ)/D*(1*Y (parameter e t)*conj (-W 0))=((1+t:ℝ):ℂ) := by
    rw [g.radial_point h i,map_neg,one_mul,mul_neg, mul_assoc _ (W 0),c]
    push_cast
    field_simp
    linear_combination (1+(t:ℂ))*a
  rw [j] at b
  exact b.congr (fun n => (scaled_load (P n.1) h n.2).symm)

theorem norm_load (h : e^2=1) (i : t ∈ Icc 0 endTime) :
    Tendsto (fun n => lengthSq (sample (P n.1) e n.2)) (focus t)
      (𝓝 ((1-γ*t)^2)) := by
  have q := ((g.generator t).mul (g.position h i)).norm.pow 2
  rw [one_mul,Complex.norm_real,Real.norm_eq_abs,sq_abs] at q
  apply q.congr
  intro n
  rw [← load_norm,point_load (P n.1) h g.peak,norm_mul _ (conj _),RCLike.norm_conj,
    tangent_norm _ _ g.peak,mul_one]

theorem weight (h : e^2=1) (i : t ∈ Icc 0 endTime) :
    Tendsto (fun n => (chart (P n.1) e h).weight n.2) (focus t)
      (𝓝 (waveHeight t)) := by
  have q := (g.stress h i).norm
  rw [norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Ray.height_nn i)] at q
  exact q.congr fun n => layer_norm _ _ (tangent_norm (P n.1) e g.peak n.2)

end Short

end

/-! ## Both radial entries are available at any sequence attaining the leading length -/

section

open Spiral Spiral.Frame
open Ray (waveHeight endTime)
variable {p : Profile} {e s t a b u r : ℝ} {v : Vector4}

variable {P : ℕ → Profile} {Y W : ℝ → ℂ} {φ : ℕ → ℕ}

abbrev endArc (P : ℕ → Profile) (e : ℝ) (h : e^2=1) := fun n => chart (P n) e h

theorem load_im (v : Vector4) : (loadVector v).im=v 2 := by simp [loadVector]
theorem load_re (v : Vector4) : (loadVector v).re=v 3 := by simp [loadVector]

theorem entry_strip (i : t ∈ Ico (-(ρ/2)) 0) : t ∈ Ioo (-1:ℝ) 0 :=
  ⟨lt_of_lt_of_le (by unfold ρ;norm_num) i.1,i.2⟩

namespace Short
variable (g : Short P Y W)
include g

theorem front (h : e^2=1) : Front (endArc P e h) (ρ/2) := by
  refine ⟨_root_.half_pos ρ_pos,le_rfl,g.scale,g.dil,g.vanish,?_,?_,?_,?_⟩
  · intro t i
    have v := (Complex.continuous_im.tendsto _).comp (g.radial_support h (entry_strip i))
    simp only [Function.comp_def,load_im,Complex.ofReal_im] at v
    exact v
  · intro t i
    have v := (Complex.continuous_re.tendsto _).comp (g.radial_support h (entry_strip i))
    simp only [Function.comp_def,load_re,Complex.ofReal_re] at v
    exact v
  · have v := g.norm_load h ⟨le_rfl,Ray.endTime_pos.le⟩
    rw [mul_zero,sub_zero,one_pow] at v
    exact v
  · intro t i
    have a : t<endTime := by
      rw [endTime,lt_div_iff₀ γ_pos]
      have b := mul_lt_of_lt_one_right i.1 gamma_lt_one
      have c : ρ/2<1 := by unfold ρ;norm_num
      exact b.trans (i.2.trans_lt (by linarith only [c]))
    have q := (g.weight h ⟨i.1.le,a.le⟩).comp (at_focus t)
    simp only [Function.comp_def] at q
    exact ⟨waveHeight t,Ray.height_pos ⟨i.1,a⟩,q⟩

theorem half (h : e^2=1) : HalfWave (endArc P e h) Ray.center := by
  refine ⟨⟨ρ/2,g.front h,cpos,cend,?_,?_⟩,
    ⟨fun n => point (P n) e (W 0),fun n => tangent (P n) e (W 0),cend,
      fun n => point_d (P n) h _, fun n => tangent_norm (P n) _ g.peak,?_,?_⟩⟩
  · exact fun t i => g.norm_load h ⟨i.1,i.2.trans cend.le⟩
  · exact fun t i => g.weight h ⟨i.1,i.2.trans cend.le⟩
  · exact fun t i => g.position h ⟨i.1,i.2.trans cend.le⟩
  · exact fun t i => g.stress h ⟨i.1,i.2.trans cend.le⟩

theorem balance :
    ∃ φ, StrictMono φ ∧ ∃ σ σ', Balance (endArc (P ∘ φ) 1 (by norm_num)) σ σ' := by
  apply two_ends (g.half (e:=1) (by norm_num)) (g.half (e:=-1) (by norm_num))
  refine ⟨fun _ => rfl,?_⟩
  intro n
  simp only [endArc,kick_at]
  ring

end Short

end

end Excess

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Excess.Short.scale
#print axioms ClosedSimilarity.Limits.Excess.Short.straight
#print axioms ClosedSimilarity.Limits.Excess.Short.radial_velocity
#print axioms ClosedSimilarity.Limits.Excess.Short.position
#print axioms ClosedSimilarity.Limits.Excess.Short.stress
#print axioms ClosedSimilarity.Limits.Excess.Short.radial_support
#print axioms ClosedSimilarity.Limits.Excess.Short.norm_load
#print axioms ClosedSimilarity.Limits.Excess.Short.front
#print axioms ClosedSimilarity.Limits.Excess.Short.half
#print axioms ClosedSimilarity.Limits.Excess.Short.balance
