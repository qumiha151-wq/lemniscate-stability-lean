import SolitonClassification.Excess.SharpLength

/-! # Projected length loss on a complete return -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Excess

section

variable {e s t x y b a κ δ M R X ε : ℝ} {p : Profile} {z : Motion}

variable {d : Dial}

variable {B K C u v : ℝ}

variable {P : ℕ → Profile}

variable {E F : ℂ} {Y W : ℝ → ℂ} {φ : ℕ → ℕ}

def waste (p : Profile) (E : ℂ) (s t : ℝ) : ℝ :=
  t-s-((p.X t-p.X s)*conj E).re

theorem waste_add (p : Profile) (E : ℂ) (s t r : ℝ) :
    waste p E s t+waste p E t r=waste p E s r := by
  simp only [waste,sub_mul,Complex.sub_re]
  ring

theorem point_lip (p : Profile) (l : s≤t) : ‖p.X t-p.X s‖≤t-s := by
  have b : ‖p.X t-p.X s‖ ≤ 1*‖t-s‖ :=
    convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f:=p.X) (f':=p.T) (fun u _ => (p.c.lowBendingCurve.curve_deriv u).hasDerivWithinAt)
      (fun u _ => (p.c.lowBendingCurve.tangent_unit u).le) (mem_univ s) (mem_univ t)
  rw [one_mul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr l)] at b
  exact b

theorem waste_nn (p : Profile) (h : ‖E‖=1) (l : s≤t) : 0≤waste p E s t := by
  have b := point_lip p l
  refine sub_nonneg.mpr ((Complex.re_le_norm _).trans ?_)
  rwa [norm_mul,RCLike.norm_conj,h,mul_one]

theorem waste_mono (p : Profile) (h : ‖E‖=1) (a : s≤x) (b : y≤t) :
    waste p E x y≤waste p E s t := by
  rw [←waste_add p E s x t,←waste_add p E x y t]
  exact (le_add_of_nonneg_right (waste_nn p h b)).trans (le_add_of_nonneg_left (waste_nn p h a))

theorem project_sq (Z : ℂ) (h : ‖E‖=1) (x : ℝ) :
    ‖Z-(x:ℂ)*E‖^2=‖Z‖^2-2*x*(Z*conj E).re+x^2 := by
  have e := congrArg (· ^ (2:ℕ)) h
  simp only [←Complex.normSq_eq_norm_sq,Complex.normSq_apply,one_pow] at e
  simp only [←Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.conj_re,Complex.conj_im]
  linear_combination x^2*e

theorem projection_sq (p : Profile) (h : ‖E‖=1) (l : s≤t) :
    ‖p.X t-p.X s-↑(t-s)*E‖^2 ≤ 2*(t-s)*waste p E s t := by
  have b := point_lip p l
  rw [project_sq _ h,waste]
  linarith only [pow_le_pow_left₀ (norm_nonneg _) b 2]

end

/-! ## An exact tangent integral over the return in physical units -/

section

variable {e s t x y b a κ δ M R X ε : ℝ} {p : Profile} {z : Motion}

variable {d : Dial}

variable {B K C u v : ℝ}

variable {P : ℕ → Profile}

variable {E F : ℂ} {Y W : ℝ → ℂ} {φ : ℕ → ℕ}

theorem tangent_unit (p : Profile) (x : ℝ) : ‖p.T x‖=1 :=
  p.c.lowBendingCurve.tangent_unit _

theorem tangent_cont (p : Profile) : Continuous p.T :=
  continuous_iff_continuousAt.mpr fun t =>
    (p.c.lowBendingCurve.tangent_deriv t).continuousAt

theorem waste_integral (p : Profile) (h : ‖E‖=1) (s t : ℝ) :
    (∫ x in s..t, ‖p.T x-E‖^2)=2*waste p E s t := by
  have u : Continuous (fun x => ‖p.T x-E‖^2) :=
    ((tangent_cont p).sub continuous_const).norm.pow _
  have k (x : ℝ) : HasDerivAt (fun x => 2*(x-(p.X x*conj E).re)) (‖p.T x-E‖^2) x := by
    have j : HasDerivAt (fun x => (p.X x*conj E).re) (p.T x*conj E).re x :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt _
        ((p.c.lowBendingCurve.curve_deriv _).mul_const _)
    have e := project_sq (p.T x) h 1
    rw [Complex.ofReal_one,one_mul,tangent_unit] at e
    apply (((hasDerivAt_id' x).sub j).const_mul 2).congr_deriv
    linarith only [e]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => k x) (u.intervalIntegrable _ _)]
  rw [waste,sub_mul (p.X t),Complex.sub_re]
  ring

def inward (p : Profile) := -p.slow.W 0
def afterWave (p : Profile) (C : ℝ) := p.arcAt (rightTime p C)
def beforeWave (p : Profile) (C : ℝ) := p.arcAt (-leftTime p C)+p.c.period

theorem inward_norm (p : Profile) : ‖inward p‖=1 := (norm_neg _).trans p.slow_peak

theorem period_waste (p : Profile) (C : ℝ) :
    waste p (inward p) (afterWave p C) (beforeWave p C)=p.A*loss p C := by
  have h : Function.Periodic p.X p.c.period := p.c.lowBendingCurve.curve_periodic
  have j : (p.A:ℂ)*chord p C=(p.X (p.arcAt (rightTime p C))-p.X (p.arcAt (-leftTime p C)))*
      conj (p.slow.W 0) := by
    rw [chord,Peak.base,←mul_assoc,mul_sub]
    change ((p.A:ℂ)*(p.X _/p.A)-(p.A:ℂ)*(p.X _/p.A))*_=_
    rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr p.Ap.ne'),
      mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr p.Ap.ne')]
  rw [waste,afterWave,beforeWave,h _,inward,map_neg,mul_neg,←neg_mul,neg_sub,←j,
    Complex.re_ofReal_mul,loss,spanTime,Profile.length,Profile.arcAt,Profile.arcAt]
  have a := p.Ap
  field_simp
  ring

end

/-! ## Both limiting cut times and the vanishing integral of squared tangent deviations -/

section

variable {e s t x y b a κ δ M R X ε : ℝ} {p : Profile} {z : Motion}

variable {d : Dial}

variable {B K C u v : ℝ}

variable {P : ℕ → Profile}

variable {E F : ℂ} {Y W : ℝ → ℂ} {φ : ℕ → ℕ}

theorem Narrow.duration_bound (f : Narrow p C) (i : e^2=1) :
    |omega0*duration p C i-1|≤56*C*mesh p := by
  let d := f.side i
  have v := f.cp
  have u := mesh_pos p
  have g := Ray.envelope_diff (f:=fun s => omega0*d.time s-sin s)
    (g:=fun s => 13*C*mesh p*s) f.angle_pos.le (by
      intro s j
      refine ⟨_,_,((Dial.dtime ((f.central i).active s j)).const_mul omega0).sub
        (Real.hasDerivAt_sin s),hasDerivAt_const_mul _,?_⟩
      rw [mul_div_cancel₀ _ omega0_pos.ne']
      exact f.radius_close i j)
  simp only [d,Dial.time_zero,mul_zero,sin_zero,sub_zero] at g
  have t := sin_gap_linear f.angle_pos.le f.angle_lt
  rw [f.stop_cos] at t
  rw [f.duration_eq]
  have y := mul_le_mul_of_nonneg_left (quarter_bound f.angle_lt) (by positivity : 0≤C*mesh p)
  refine abs_le.mpr ⟨by linarith only [(abs_le.mp g).1,t,y],?_⟩
  linarith only [(abs_le.mp g).2,y,sin_le_one (stopAngle p C),mul_pos v u]

theorem Critical.duration_limit (f : Critical P)
    (k : ∀ᶠ n in atTop, Narrow (P n) C) (i : e^2=1) :
    Tendsto (fun n => duration (P n) C i) atTop (𝓝 halfTime) := by
  have v := (mesh_limit f.high).const_mul (56*C)
  rw [mul_zero] at v
  have a : Tendsto (fun n => omega0*duration (P n) C i) atTop (𝓝 1) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simp only [Real.dist_eq]
    exact squeeze_zero' (Eventually.of_forall fun n => abs_nonneg _) (k.mono fun n h =>
      h.duration_bound i) v
  exact (a.div_const omega0).congr (fun n => mul_div_cancel_left₀ _ omega0_pos.ne')

theorem Vanishing.tangent_integral (f : Vanishing P)
    (k : ∀ᶠ n in atTop, Narrow (P n) C) :
    Tendsto (fun n => ∫ x in afterWave (P n) C..beforeWave (P n) C,
      ‖(P n).T x-inward (P n)‖^2) atTop (𝓝 0) := by
  have e := (f.physical_loss k).const_mul 2
  rw [mul_zero] at e
  exact e.congr (fun n => by rw [waste_integral _ (inward_norm _),period_waste])

end

end Excess

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Excess.waste_mono
#print axioms ClosedSimilarity.Limits.Excess.projection_sq
#print axioms ClosedSimilarity.Limits.Excess.period_waste
#print axioms ClosedSimilarity.Limits.Excess.waste_integral
#print axioms ClosedSimilarity.Limits.Excess.Critical.duration_limit
#print axioms ClosedSimilarity.Limits.Excess.Vanishing.tangent_integral
