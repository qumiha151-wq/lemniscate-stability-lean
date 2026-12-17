import Migration.Stress.Window

/-! Pointwise weighted energy inequality and a spatial correction. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Stress
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

section

open Real MeasureTheory
open scoped Interval

/-- Five applications of Young's inequality. The last two control
the cost of differentiating the correction. -/
theorem five_squares (A X Y Z : ℝ) :
    -Z^2/2+(6*A*Y+18*A^2*X+5*A*X^2)*Z ≤
    11000*A^4*X^2+132*A^2*X^4+
      (64*A^2*(Y^2-X*Z-X^4/2)-320*A^3*X*Y) := by
  linarith only [sq_nonneg (Z-12*A*Y),sq_nonneg (Z-144*A^2*X),
    sq_nonneg (Z-40*A*X^2),sq_nonneg (Z-256*A^2*X),sq_nonneg (5*A*Y-32*A^2*X),
    sq_nonneg (A*Y),sq_nonneg (A^2*X)]

namespace Window
variable (w : Window) (p : Jet)

/-- Coefficient of the mixed term in the weighted energy derivative. -/
def mixed (s : ℝ) :=
  2*w.dW s*p.dk s + w.ddW s*p.k s + w.nW s*p.k s^2/2

def rate (s : ℝ) := -w.W s*p.F s^2 - p.F s*w.mixed p s

def correction (a s : ℝ) := 64*a^2*w.u s^5*(p.k s*p.dk s)

def dCorrection (a s : ℝ) := 64*a^2*(5*w.u s^4*w.du s*(p.k s*p.dk s) +
    w.u s^5*(p.dk s^2+p.k s*p.ddk s))

end Window

namespace Valid
variable {p : Jet} {w : Window} {L a : ℝ} (h : Valid p w L a)
include h

theorem W_deriv (s : ℝ) : HasDerivAt w.W (w.dW s) s := by
  apply ((h.d0 s).pow 3).congr_deriv
  norm_num [Window.dW]

theorem dW_deriv (s : ℝ) : HasDerivAt w.dW (w.ddW s) s := by
  apply ((((h.d0 s).pow 2).const_mul 3).mul (h.d1 s)).congr_deriv
  norm_num [Window.ddW]
  ring

theorem dW_bound (s : ℝ) : |w.dW s| ≤ 3*a*w.u s^4 := by
  rw [Window.dW,abs_mul,abs_of_nonneg (show 0 ≤ 3*w.u s^2 by positivity)]
  linarith only [mul_le_mul_of_nonneg_left (h.ds s) (show 0 ≤ 3*w.u s^2 by positivity)]

theorem nW_bound (s : ℝ) : |w.nW s| ≤ 3*a*w.u s^4 := by
  rw [Window.nW,abs_mul,abs_of_nonneg (show 0 ≤ 3*w.u s^2 by positivity)]
  linarith only [mul_le_mul_of_nonneg_left (h.dn s) (show 0 ≤ 3*w.u s^2 by positivity)]

theorem ddW_bound (s : ℝ) :
    |w.ddW s| ≤ 18*a^2*w.u s^5 + 3*a*w.u s^4*|p.k s| := by
  have u := h.u_pos s
  have q := pow_le_pow_left₀ (abs_nonneg _) (h.ds s) 2
  rw [sq_abs] at q
  unfold Window.ddW
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg (show 0 ≤ 6*w.u s*w.du s^2 by positivity),
    abs_mul,abs_of_nonneg (show 0 ≤ 3*w.u s^2 by positivity)]
  linarith only [mul_le_mul_of_nonneg_left q (show 0 ≤ 6*w.u s by positivity),
    mul_le_mul_of_nonneg_left (h.dss s) (show 0 ≤ 3*w.u s^2 by positivity)]

theorem mixed_bound (s : ℝ) :
    |w.mixed p s| ≤ w.W s*(6*(a*w.u s)*|p.dk s| +
      18*(a*w.u s)^2*|p.k s|+5*(a*w.u s)*p.k s^2) := by
  have a0 := h.scale
  have u := h.u_pos s
  unfold Window.mixed
  refine (abs_add_le _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
  rw [abs_div,abs_mul,abs_mul,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg (p.k s))]
  norm_num
  unfold Window.W
  have e : 3*a*w.u s^4*|p.k s| *|p.k s|=3*a*w.u s^4*p.k s^2 := by
    rw [mul_assoc,← pow_two,sq_abs]
  linarith only [mul_le_mul_of_nonneg_right (h.dW_bound s) (abs_nonneg (p.dk s)),
    mul_le_mul_of_nonneg_right (h.ddW_bound s) (abs_nonneg (p.k s)),
    mul_le_mul_of_nonneg_right (h.nW_bound s) (sq_nonneg (p.k s)),e,
    show 0 ≤ a*w.u s^4*p.k s^2 by positivity]

end Valid

end

section

open Real MeasureTheory
open scoped Interval

namespace Valid
variable {p : Jet} {w : Window} {L a : ℝ} (h : Valid p w L a)
include h

theorem cor_deriv (s : ℝ) :
    HasDerivAt (w.correction p a) (w.dCorrection p a s) s := by
  apply (((((h.d0 s).pow 5).const_mul (64*a^2))).mul ((p.d0 s).mul (p.d1 s))).congr_deriv
  norm_num [Window.dCorrection]
  ring

theorem cor_bound (s : ℝ) :
    w.W s*(64*(a*w.u s)^2*(p.dk s^2-|p.k s| *|p.F s|-p.k s^4/2)
      -320*(a*w.u s)^3*|p.k s| *|p.dk s|) ≤ w.dCorrection p a s := by
  have a0 := h.scale
  have u := h.u_pos s
  have e : -(|p.k s| *|p.F s|) ≤ p.k s*p.F s := by
    rw [← abs_mul]; exact neg_abs_le _
  have r : -(a*w.u s^2*(|p.k s| *|p.dk s|)) ≤ w.du s*(p.k s*p.dk s) := by
    rw [← abs_mul]
    refine le_trans ?_ (neg_abs_le _)
    rw [abs_mul (w.du s)]
    exact neg_le_neg (mul_le_mul_of_nonneg_right (h.ds s) (abs_nonneg _))
  have f : p.ddk s = p.F s-p.k s^3/2 := by unfold Jet.F; ring
  unfold Window.dCorrection Window.W
  rw [f]
  linarith only [mul_le_mul_of_nonneg_left e (show 0 ≤ 64*a^2*w.u s^5 by positivity),
    mul_le_mul_of_nonneg_left r (show 0 ≤ 320*a^2*w.u s^4 by positivity)]

theorem loss (s : ℝ) :
    w.rate p s + w.W s*p.F s^2/2 ≤
      w.W s*(11000*(a*w.u s)^4*p.k s^2+132*(a*w.u s)^2*p.k s^4)+w.dCorrection p a s := by
  have h₁ := five_squares (a*w.u s) |p.k s| |p.dk s| |p.F s|
  rw [show |p.k s|^4 = (|p.k s|^2)^2 by ring] at h₁
  simp only [sq_abs] at h₁
  have e : -(p.F s*w.mixed p s) ≤ |p.F s| *|w.mixed p s| := by
    rw [← abs_mul]; exact neg_le_abs _
  unfold Window.rate
  linarith only [mul_le_mul_of_nonneg_left h₁ (h.W_pos s).le,e,h.cor_bound s,
    mul_le_mul_of_nonneg_left (h.mixed_bound s) (abs_nonneg (p.F s))]

theorem loss_at {s M : ℝ} (hm : w.u s^2*p.k s^2 ≤ M) :
    w.rate p s + w.W s*p.F s^2/2 ≤
      (11000*a^4+132*a^2*M)*(w.W s*p.k s^2)+w.dCorrection p a s := by
  refine (h.loss s).trans (add_le_add_left ?_ _)
  have q := pow_le_pow_left₀ (h.u_pos s).le (h.unit s).2 4
  have z := h.W_pos s
  linarith only [mul_le_mul_of_nonneg_left hm
    (show 0 ≤ 132*a^2*w.W s*p.k s^2 by positivity),
    mul_le_mul_of_nonneg_left q (show 0 ≤ 11000*a^4*w.W s*p.k s^2 by positivity)]

end Valid

end

section

open Real MeasureTheory
open scoped Interval

namespace Valid
variable {p : Jet} {w : Window} {L a : ℝ} (h : Valid p w L a)
include h

theorem cdW : Continuous w.dW :=
  continuous_iff_continuousAt.mpr fun s => (h.dW_deriv s).continuousAt

theorem cddW : Continuous w.ddW :=
  (((h.cu.const_mul _).mul (h.cdu.pow 2))).add (((h.cu.pow 2).const_mul _).mul h.c2)

theorem cnW : Continuous w.nW := ((h.cu.pow 2).const_mul _).mul h.cn
theorem cmixed : Continuous (w.mixed p) :=
  (((h.cdW.const_mul _).mul p.cdk).add (h.cddW.mul p.ck)).add ((h.cnW.mul (p.ck.pow 2)).div_const _)
theorem crate : Continuous (w.rate p) :=
  (h.cW.neg.mul (p.cF.pow 2)).sub (p.cF.mul h.cmixed)
theorem cdCorrection : Continuous (w.dCorrection p a) :=
  (((((h.cu.pow 4).const_mul _).mul h.cdu).mul (p.ck.mul p.cdk)).add
    ((h.cu.pow 5).mul ((p.cdk.pow 2).add (p.ck.mul p.c2)))).const_mul _

theorem cor_zero : (∫ s in (0:ℝ)..L, w.dCorrection p a s) = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => h.cor_deriv s)
    (h.cdCorrection.intervalIntegrable ..)]
  have e : w.u L = w.u 0 := by simpa using h.pu 0
  unfold Window.correction
  rw [e,h.k0,h.dk0,sub_self]

theorem rate_bound {M : ℝ} (hm : ∀ s ∈ Icc 0 L, w.u s^2*p.k s^2 ≤ M) :
    (∫ s in (0:ℝ)..L, w.rate p s) + w.Z p L/2 ≤
      (22000*a^4+264*a^2*M)*w.P p L := by
  let C := 11000*a^4+132*a^2*M
  let g := fun s => w.W s*p.F s^2/2
  let e := fun s => w.W s*p.k s^2
  have cg : Continuous g := (h.cW.mul (p.cF.pow 2)).div_const _
  have ce : Continuous e := h.cW.mul (p.ck.pow 2)
  have u := intervalIntegral.integral_mono_on (μ:=volume)
    (f:=fun s => w.rate p s+g s) (g:=fun s => C*e s+w.dCorrection p a s)
    h.pos.le ((h.crate.add cg).intervalIntegrable ..)
    (((ce.const_mul _).add h.cdCorrection).intervalIntegrable ..)
    (fun s hs => h.loss_at (hm s hs))
  rw [intervalIntegral.integral_add (h.crate.intervalIntegrable ..) (cg.intervalIntegrable ..),
    intervalIntegral.integral_add ((ce.const_mul C).intervalIntegrable ..)
      (h.cdCorrection.intervalIntegrable ..),
    intervalIntegral.integral_const_mul,h.cor_zero] at u
  unfold g e C at u
  rw [intervalIntegral.integral_div] at u
  unfold Window.P Window.Z
  linarith only [u]

end Valid

end

section

open Real MeasureTheory
open scoped Interval

/-- Eliminate the weighted maximum without taking fractional powers. -/
theorem absorb_maximum {a P Z M : ℝ} (ha : 0 < a) (hp : 0 ≤ P) (hz : 0 ≤ Z)
    (hm : 0 ≤ M) (h : M ≤ 1600*a*P ∨ M^3 ≤ 204800*P*Z) :
    264*a^2*M*P ≤ Z/4+1500000*a^3*P^2 := by
  rcases h with b | b
  · linarith only [mul_le_mul_of_nonneg_left b (show 0 ≤ a^2*P by positivity),
      hz,show 0 ≤ a^3*P^2 by positivity]
  rcases hp.eq_or_lt with eq | ep
  · rw [← eq]
    linarith only [hz]
  apply le_of_mul_le_mul_left _ ep
  have v := mul_nonneg (sq_nonneg (M-8500*a*P)) (show 0 ≤ M+17000*a*P by positivity)
  linarith only [v,b,show 0 ≤ a^3*P^3 by positivity,
    show 0 ≤ M*a^2*P^2 by positivity]

namespace Valid
variable {p : Jet} {w : Window} {L a : ℝ} (h : Valid p w L a)
include h

/-- A weighted energy inequality using only P and the fixed length scale.
In particular the total energy and length need not be bounded in advance. -/
theorem bending :
    (∫ s in (0:ℝ)..L, w.rate p s) + w.Z p L/4 ≤
      22000*a^4*w.P p L + 1500000*a^3*(w.P p L)^2 := by
  obtain ⟨M,mp,hm,b⟩ := h.max_weighted
  linarith only [h.rate_bound hm,absorb_maximum h.scale h.P_nn h.Z_nn mp b]

end Valid

end

end MigrationGeometry.Stress
