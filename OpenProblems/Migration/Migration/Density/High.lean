import Migration.Density.Recovery
import Migration.Density.Equations
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! The resolved regime with a given scalar forcing. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Density
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

section

namespace Phase

theorem acceleration_aux {b W : ℂ} {K : ℝ} (bb : ‖b‖≤K) (bw : ‖W‖≤K)
    (F u v : ℂ) : ‖F+b*v-W*u‖^2 ≤ 2*‖F‖^2+4*K^2*(‖u‖^2+‖v‖^2) := by
  have h := diff_squares (b*v) (W*u)
  rw [norm_mul,norm_mul,mul_pow,mul_pow] at h
  rw [add_sub_assoc]
  linarith [two_squares F (b*v-W*u),
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) bb 2) (sq_nonneg ‖v‖),
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) bw 2) (sq_nonneg ‖u‖)]

theorem acceleration (o : Phase) {μ t : ℝ} (pm : 0<μ) (ht : 1≤t)
    (hd : 1≤t*(μ*o.d)^2) (hs : ‖o.om/(μ:ℂ)^2‖≤1) (q : ℝ) :
    ‖o.force q‖^2≤2*‖o.F q‖^2+4*(Mass.cap t)^2*
      (μ^4*‖o.u q‖^2+μ^2*‖o.v q‖^2) := by
  have j : |2*(1+o.d^2)|≤4 := by
    rw [abs_of_nonneg (by positivity)]
    nlinarith [o.small,o.pos]
  let m := o.stretch pm
  let x := q*μ
  have hx : x/μ=q := mul_div_cancel_right₀ q pm.ne'
  have hb : ‖(m.b x:ℂ)‖≤Mass.cap t := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact (m.drift ht hd x).trans (Mass.caps ht).1
  have a := acceleration_aux hb (m.vcap ht hd hs j x) (o.F (x/μ))
    (liftF μ ((μ:ℂ)^2) o.u x) (liftF μ (μ:ℂ) o.v x)
  have d := lift_d pm 1 x (o.dv (x/μ))
  rw [mul_one,one_mul] at d
  rw [(o.lift_v pm x).unique d,hx] at a
  simp only [liftF,hx,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pm] at a
  exact a.trans (le_of_eq (by ring))

end Phase

end

section

namespace Phase
open Real

def total (t : ℝ) := Mass.control t + 2 + 4*(Mass.cap t)^2 * Mass.control t

theorem ctrl {t : ℝ} (ht : 1≤t) : 0<Mass.control t := by
  have e := Mass.caps ht
  have h : 0<Mass.width t := lt_of_lt_of_le zero_lt_one e.2.1
  have g : 0≤Mass.cap t := by linarith [e.1]
  have a := Oscillator.bound_pos h g
  unfold Mass.control
  positivity

theorem total_pos {t : ℝ} (ht : 1≤t) : 0<total t := by
  unfold total
  have h := ctrl ht
  positivity

/-- Full-period, uniform height and slope estimates including the turns.
The only source is the regular combination s G - 2d R/M. -/
theorem high (o : Phase) {μ N t : ℝ} (hm : 1≤μ) (ht : 1≤t)
    (hd : 1≤t*(μ*o.d)^2) (hn : 0≤N)
    (hs : ‖o.om/(μ:ℂ)^2‖≤1) (hi : 1/2 ≤ |(o.om/(μ:ℂ)^2).im|)
    (py : Function.Periodic o.y (2*π)) (pz : Function.Periodic o.z (2*π))
    (src : ∀ q, ‖o.F q‖^2≤N*(1+(μ*Real.sin q)^2)) :
    ∀ q, μ^2*‖o.y q‖^2+‖o.z q‖^2≤74*total t*N := by
  have pm := lt_of_lt_of_le zero_lt_one hm
  have c := ctrl ht
  have p := mul_nonneg (total_pos ht).le hn
  have b := o.resolved pm ht hd hn hs hi py pz src
  have e (q : ℝ) : μ^4*‖o.u q‖^2+μ^2*‖o.v q‖^2 ≤ total t*N*(1+(μ*sin q)^2) := by
    refine (b q).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hn)
      (by positivity))
    unfold total
    exact le_add_of_le_of_nonneg (by linarith) (by positivity)
  have f (q : ℝ) : ‖o.force q‖^2 ≤ total t*N*(1+(μ*sin q)^2) := by
    refine (o.acceleration pm ht hd hs q).trans ?_
    unfold total
    linarith [src q, mul_le_mul_of_nonneg_left (b q)
      (show 0≤4*(Mass.cap t)^2 by positivity),
      show 0≤Mass.control t*N*(1+(μ*sin q)^2) by positivity]
  intro q
  linarith [o.restore_y hm p py e q,o.restore_z hm p py pz e f q]
end Phase

end

section

namespace Root
variable {μ : ℝ} {z a : ℂ}

theorem choose (z : ℂ) : ∃ a : ℂ, a^2 = z :=
  IsAlgClosed.exists_pow_nat_eq _ zero_lt_two

theorem norm (h : z.re = 1/2) (m : μ^2=1+|z.im|) : ‖z‖ ≤ μ^2 := by
  have e : ‖z‖^2=z.re^2+z.im^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply,sq,sq]
  rw [h] at e
  rw [m]
  nlinarith [abs_nonneg z.im,sq_abs z.im,norm_nonneg z]

theorem size (h : z.re = 1/2) (m : μ^2=1+|z.im|) (hm : 0<μ) (ha : a^2 = z) :
    ‖a‖≤μ ∧ μ≤2*|a.re| := by
  have b : ‖a‖^2=‖z‖ := by rw [←ha,norm_pow]
  have e : ‖a‖^2=a.re^2+a.im^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply,sq,sq]
  have f : a.re^2-a.im^2=1/2 := by
    rw [←ha,pow_two,Complex.mul_re] at h
    simpa only [pow_two] using h
  constructor
  · nlinarith [norm h m,norm_nonneg a]
  · nlinarith [Complex.abs_im_le_norm z,abs_nonneg a.re,sq_abs a.re,norm_nonneg z]

theorem normalized (h : z.re = 1/2) (m : μ^2=1+|z.im|) (hm : 2≤μ^2) :
    ‖z/(μ:ℂ)^2‖≤1 ∧ 1/2≤|(z/(μ:ℂ)^2).im| := by
  have p : 0<μ^2 := by linarith
  constructor
  · rw [norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
      div_le_iff₀ p,one_mul]
    exact norm h m
  · rw [←Complex.ofReal_pow,Complex.div_ofReal_im,abs_div,abs_of_pos p,le_div_iff₀ p]
    linarith
end Root

end

end MigrationGeometry.Density
