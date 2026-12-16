import Mathlib.Analysis.Calculus.Deriv.MeanValue
import LemniscateSpectrum.Quarter
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import LemniscateSpectrum.Invariants

/-! Explicit arclength parametrization and the Frenet frame. -/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace LemniscateSpectrum
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

section

open Real
namespace Bernoulli

def pace (t : ℝ) := √((1 + cos t ^ 2)/2)
def stretch (t : ℝ) := (pace t)⁻¹
def arc (t : ℝ) := ∫ s in (0:ℝ)..t, stretch s

theorem pace_pos (t : ℝ) : 0 < pace t := by unfold pace; positivity

theorem pace_sq (t : ℝ) : pace t ^ 2 = (1 + cos t ^ 2)/2 := sq_sqrt (by positivity)

theorem speed (t : ℝ) : 1 ≤ stretch t := by
  have h : pace t ≤ 1 := by nlinarith [pace_sq t,cos_sq_le_one t]
  rw [stretch,← one_div,le_div_iff₀ (pace_pos _),one_mul]
  exact h

theorem continuous_stretch : Continuous stretch := by
  exact (show Continuous pace by unfold pace;fun_prop).inv₀ (fun t => (pace_pos t).ne')

theorem arc_deriv (t : ℝ) : HasDerivAt arc (stretch t) t :=
  intervalIntegral.integral_hasDerivAt_right (continuous_stretch.intervalIntegrable _ _)
    (continuous_stretch.stronglyMeasurableAtFilter _ _) continuous_stretch.continuousAt

theorem arc_zero : arc 0 = 0 := by simp [arc]

theorem increasing : StrictMono arc := by
  apply strictMono_of_deriv_pos
  intro t
  rw [(arc_deriv t).deriv]; linarith [speed t]

theorem onto : Function.Surjective arc := by
  have d (t : ℝ) : HasDerivAt (fun x => arc x - x) (stretch t - 1) t :=
    (arc_deriv t).sub (hasDerivAt_id' t)
  have h := monotone_of_deriv_nonneg (fun t => (d t).differentiableAt)
    (fun t => by rw [(d t).deriv]; exact sub_nonneg.mpr (speed _))
  have c := continuous_iff_continuousAt.mpr fun t => (arc_deriv t).continuousAt
  intro t
  have a := h (min_le_right t 0)
  have b := h (le_max_right t 0)
  simp only [arc_zero,sub_zero] at a b
  exact intermediate_value_univ (min t 0) (max t 0) c
    (show t ∈ _ from ⟨by linarith [min_le_left t (0:ℝ)],by linarith [le_max_left t (0:ℝ)]⟩)

def phase : ℝ ≃o ℝ := (increasing.orderIsoOfSurjective arc onto).symm

theorem phase_arc (t : ℝ) : phase (arc t) = t := phase.apply_symm_apply t
theorem arc_phase (x : ℝ) : arc (phase x) = x := phase.symm_apply_apply x

theorem phase_deriv (x : ℝ) : HasDerivAt phase (pace (phase x)) x := by
  have d := HasDerivAt.of_local_left_inverse (phase.continuous.continuousAt (x:=x))
    (arc_deriv (phase x)) (by unfold stretch;exact inv_ne_zero (pace_pos _).ne')
    (Eventually.of_forall arc_phase)
  simpa only [stretch,inv_inv] using d

end Bernoulli

end

section

open Real
namespace Bernoulli

def P := arc π

theorem pos : 0 < P := by
  have h := increasing pi_pos
  rw [arc_zero] at h
  exact h

theorem reflect_arc (t : ℝ) : arc (π-t) = P-arc t := by
  have a := intervalIntegral.integral_comp_sub_left (a:=0) (b:=t) stretch π
  have e (u) : stretch (π-u) = stretch u := by simp [stretch,pace,cos_pi_sub]
  simp only [e,sub_zero] at a
  have h := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    (continuous_stretch.intervalIntegrable 0 (π-t)) (continuous_stretch.intervalIntegrable _ π)
  rw [←a] at h
  exact eq_sub_of_add_eq h

theorem add_arc (t : ℝ) : arc (t+π) = arc t + P := by
  have a := intervalIntegral.integral_comp_add_right (a:=0) (b:=t) stretch π
  have e (u) : stretch (u+π) = stretch u := by simp [stretch,pace,cos_add_pi]
  simp only [e,zero_add] at a
  have h := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    (continuous_stretch.intervalIntegrable 0 π) (continuous_stretch.intervalIntegrable _ (t+π))
  rw [←a] at h
  rw [add_comm (arc t) P]
  exact h.symm

theorem phase_zero : phase 0 = 0 := by simpa only [arc_zero] using phase_arc 0

theorem phase_end : phase P = π := phase_arc _

theorem reflect (x : ℝ) : phase (P-x) = π - phase x := by
  have h := phase_arc (π-phase x)
  rw [reflect_arc,arc_phase] at h
  exact h

theorem advance (x : ℝ) : phase (x+P) = phase x + π := by
  have h := phase_arc (phase x+π)
  rw [add_arc,arc_phase] at h
  exact h

def q (x : ℝ) := cos (phase x)
def z (x : ℝ) := sin (phase x)
def r (x : ℝ) := pace (phase x)
def p (x : ℝ) := -z x*r x

theorem circle (x : ℝ) : q x^2+z x^2 = 1 := cos_sq_add_sin_sq _
theorem square (x : ℝ) : r x^2 = (1 + q x^2)/2 := pace_sq _

theorem dq (x : ℝ) : HasDerivAt q (p x) x :=
  (hasDerivAt_cos _).comp x (phase_deriv x)

theorem dz (x : ℝ) : HasDerivAt z (q x*r x) x :=
  (hasDerivAt_sin _).comp x (phase_deriv x)

theorem dr (x : ℝ) : HasDerivAt r (-q x*z x/2) x := by
  apply (((((dq x).pow 2).const_add 1).div_const 2).sqrt
    (by change (1+q x^2)/2 ≠ 0; positivity)).congr_deriv
  simp only [Pi.pow_apply,p]
  have h : r x ≠ 0 := (pace_pos _).ne'
  unfold r pace q at *
  field_simp
  ring

end Bernoulli

end

section

open Real
namespace Bernoulli

theorem dp (x : ℝ) : HasDerivAt p (-q x^3) x := by
  apply ((dz x).neg.mul (dr x)).congr_deriv
  simp only [Pi.neg_apply]
  linear_combination -q x * square x + q x / 2 * circle x

theorem energy (x : ℝ) : 2 * p x ^ 2 = 1 - q x ^ 4 := by
  unfold p
  rw [mul_pow,neg_sq,square,show z x^2 = 1-q x^2 by linarith [circle x]]
  ring

theorem decreasing (x : ℝ) (h : x ∈ Ioo (0:ℝ) P) : p x < 0 := by
  have a := phase.strictMono h.1
  have b := phase.strictMono h.2
  rw [phase_zero] at a
  rw [phase_end] at b
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (sin_pos_of_pos_of_lt_pi a b)) (pace_pos _)

/-- A concrete instance obtained from a global inverse, with no unknown parameters. -/
def profile : Profile P where
  pos := pos
  q := q
  p := p
  dq := dq
  dp := dp
  energy := energy
  start := by simp only [q,phase_zero,cos_zero]
  finish := by simp only [q,phase_end,cos_pi]
  decreasing := decreasing
  reflection x := by rw [q,q,reflect,cos_pi_sub]

theorem q_anti (x : ℝ) : q (x+P) = -q x := by rw [q,q,advance,cos_add_pi]
theorem z_anti (x : ℝ) : z (x+P) = -z x := by rw [z,z,advance,sin_add_pi]
theorem r_period (x : ℝ) : r (x+P) = r x := by simp only [r,pace,advance,cos_add_pi,neg_sq]
theorem p_anti (x : ℝ) : p (x+P) = -p x := by rw [p,p,z_anti,r_period,neg_mul]

def d : ℝ := √2 / 2

theorem d_pos : 0 < d := by unfold d;positivity
theorem d_sq : d^2 = 1/2 := by unfold d; rw [div_pow,sq_sqrt (by norm_num)]; norm_num
theorem z_sq (x : ℝ) : z x^2 = 1-q x^2 := by linarith [circle x]

/-- Cartesian components and the oriented unit tangent. -/
def X (x : ℝ) := q x*r x
def Y (x : ℝ) := d*q x*z x
def T (x : ℝ) := -d*z x*(1+2*q x^2)
def S (x : ℝ) := r x*(2*q x^2-1)

theorem coordinates (x : ℝ) :
    X x ^ 2 + Y x ^ 2 = q x ^ 2 ∧ X x ^ 2 - Y x ^ 2 = q x ^ 4 ∧ T x ^ 2 + S x ^ 2 = 1 := by
  simp only [X,Y,T,S,mul_pow,neg_sq,d_sq,z_sq,square]
  exact ⟨by ring,by ring,by ring⟩

end Bernoulli

end

section

namespace Bernoulli

theorem dX (x : ℝ) : HasDerivAt X (d*T x) x := by
  apply ((dq x).mul (dr x)).congr_deriv
  simp only [T,p]
  linear_combination -z x * square x + z x * (1+2*q x^2) * d_sq

theorem dY (x : ℝ) : HasDerivAt Y (d*S x) x := by
  apply (((dq x).const_mul d).mul (dz x)).congr_deriv
  simp only [S,p]
  linear_combination -d*r x*circle x

theorem dT (x : ℝ) : HasDerivAt T (-d*(3*q x)*S x) x := by
  apply (((dz x).const_mul (-d)).mul ((((dq x).pow 2).const_mul 2).const_add 1)).congr_deriv
  simp only [S,p,Pi.pow_apply]
  linear_combination 4*d*q x*r x*circle x

theorem dS (x : ℝ) : HasDerivAt S (d*(3*q x)*T x) x := by
  apply ((dr x).mul ((((dq x).pow 2).const_mul 2).sub_const 1)).congr_deriv
  simp only [T,p,Pi.pow_apply]
  linear_combination -4*q x*z x*square x + 3*q x*z x*(1+2*q x^2)*d_sq

theorem support (x : ℝ) : -X x*S x + Y x*T x = -q x^3 := by
  unfold X Y S T
  linear_combination -q x*(2*q x^2-1)*square x -q x*z x^2*(1+2*q x^2)*d_sq -
    q x/2*(1+2*q x^2)*circle x

theorem along (x : ℝ) : X x*T x + Y x*S x = 2*d*q x*p x := by
  unfold X Y S T p
  ring

theorem rotation (x : ℝ) :
    profile.cell.rotation.f x = Complex.ofReal (-d*(X x*T x + Y x*S x)) := by
  rw [along]
  have a : -d*(2*d*q x*p x) = -(2*q x*p x)/2 := by linear_combination -2*q x*p x*d_sq
  rw [a]
  simp only [Cell.rotation,Profile.cell,profile,Complex.ofReal_div,Complex.ofReal_neg,
    Complex.ofReal_ofNat]

theorem periodic : Function.Periodic (fun x => (X x,Y x)) (2*P) := by
  intro x
  simp only [X,Y,two_mul P,←add_assoc,q_anti,z_anti,r_period,neg_neg]

theorem bernoulli (x : ℝ) : (X x ^ 2 + Y x ^ 2)^2 = X x ^ 2 - Y x ^ 2 := by
  rw [(coordinates x).1,(coordinates x).2.1]
  ring

/-- The coordinate x has arclength element d dx, with d = 1 / √2.
The tangent angle therefore has arclength derivative 3 q. -/
theorem frame (x : ℝ) :
    T x ^ 2 + S x ^ 2 = 1 ∧
    HasDerivAt X (d*T x) x ∧ HasDerivAt Y (d*S x) x ∧
    HasDerivAt T (-d*(3*q x)*S x) x ∧ HasDerivAt S (d*(3*q x)*T x) x :=
  ⟨(coordinates x).2.2,dX x,dY x,dT x,dS x⟩

theorem stationary (x : ℝ) :
    -6*q x^3 + (3*q x)^3/2 + 15/2*(-X x*S x + Y x*T x) = 0 := by
  rw [support]
  ring

end Bernoulli

end

end LemniscateSpectrum
