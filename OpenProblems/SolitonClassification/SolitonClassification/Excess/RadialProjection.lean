import SolitonClassification.Excess.AttainmentCriterion
import SolitonClassification.Spiral.InitialSlope

/-! # A direct radial speed estimate for the outgoing segment -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Excess

section

open Spiral
variable {a b L A q K s t r R B C m c : ℝ} {u : PeriodicSupportProfile a b L}
variable {w : Arc L A q K} {z : ℕ → Arc L A q K}

/-- Radial speed in support coordinates. Its deficit is quadratic
in the normalized normal component. -/
theorem norm_vec_sq (u : PeriodicSupportProfile a b L) (s : ℝ) :
    ‖vec u s‖^2=u.q s^2+u.p s^2 := by
  rw [vec,norm_mul,dir_norm,mul_one,←Complex.normSq_eq_norm_sq]
  simp [Complex.normSq_apply]
  ring

theorem support_size (u : PeriodicSupportProfile a b L) (s : ℝ) :
    |u.q s|≤‖vec u s‖ ∧ |u.p s|≤‖vec u s‖ := by
  constructor <;> apply le_of_sq_le_sq _ (norm_nonneg _) <;>
    rw [sq_abs,norm_vec_sq] <;> simp [sq_nonneg]

theorem radial_speed (h : 0<‖vec u s‖) :
    HasDerivAt (fun x => ‖vec u x‖) (u.q s/‖vec u s‖) s := by
  have e : (fun x => ‖vec u x‖)=fun x => √(u.q x^2+u.p x^2) :=
    funext fun x => by rw [←norm_vec_sq,Real.sqrt_sq (norm_nonneg _)]
  rw [e]
  have v : u.q s^2+u.p s^2≠0 := by rw [←norm_vec_sq];positivity
  apply ((((u.dq s).pow 2).add ((u.dp s).pow 2)).sqrt v).congr_deriv
  simp only [Pi.add_apply,Pi.pow_apply]
  rw [←norm_vec_sq,Real.sqrt_sq h.le]
  norm_num
  field_simp
  ring

theorem quadratic_loss (h : 0<s) (j : s/2≤u.q s) (i : |u.p s|≤m*s) :
    |1-u.q s/‖vec u s‖|≤4*m^2 := by
  let d := ‖vec u s‖
  have g : u.q s≤d := (le_abs_self _).trans (support_size _ _).1
  have l : 0<d := by linarith only [j,h,g]
  have m₁ : 0<d+u.q s := by linarith only [j,h,l]
  change |1-u.q s/d|≤_
  rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_one l).mpr g)),show
    1-u.q s/d=(d-u.q s)/d by rw [sub_div,div_self l.ne'],div_le_iff₀ l,←mul_le_mul_iff_left₀ m₁]
  have e : d^2=u.q s^2+u.p s^2 := norm_vec_sq u s
  have p : s^2≤4*d*(d+u.q s) := by
    have r : s≤2*d := by linarith only [g,j]
    linarith only [pow_le_pow_left₀ h.le r 2,mul_nonneg l.le (show 0≤u.q s by linarith only [h,j])]
  have t := pow_le_pow_left₀ (abs_nonneg _) i 2
  rw [sq_abs,mul_pow] at t
  linarith only [t,e,mul_le_mul_of_nonneg_left p (sq_nonneg m)]

end

/-! ## Bound the normal component without integrating a logarithmic angle -/

section

open Spiral
variable {a b L A q K s t r R B C m c : ℝ} {u : PeriodicSupportProfile a b L}
variable {w : Arc L A q K} {z : ℕ → Arc L A q K}

namespace Departure
variable (w : Arc L A q K)

theorem distance_le (h : 0≤s) : ‖vec w.x s‖≤s := by
  have e := w.vec_lip s 0
  rwa [w.zero,sub_zero,sub_zero,abs_of_nonneg h] at e

theorem radial_component (i : r ∈ Icc L w.R) : r^3/2≤w.x.q (r^3) := by
  have h := w.box.one.trans i.1
  have l : 0<r^3 := by positivity
  have k : |G w.x (r^3)/r^3-1|≤1/10^9 := (w.strip.region i).d_small
  have y := (abs_le.mp k).1
  rw [le_sub_iff_add_le,le_div_iff₀ l] at y
  have m := (support_size w.x _).2.trans (distance_le w l.le)
  have v : |w.b|≤1/10 := by linarith only [w.strip.speed,w.box.small]
  have j := mul_le_mul v m (abs_nonneg _) (by norm_num)
  rw [←abs_mul] at j
  unfold G at y
  linarith only [l,y,(abs_le.mp j).1]

theorem normal_component (i : r ∈ Icc L w.R) :
    |w.x.p (r^3)|≤(w.budget r+|w.b|)*r^3 := by
  have h := w.box.one.trans i.1
  have l : 0<r^3 := by positivity
  have k : |F w.x (r^3)/r^3|≤w.budget r := w.coordinate i (jet w.x r).parts.2.2
  rw [abs_div,abs_of_pos l,div_le_iff₀ l] at k
  have m := (support_size w.x _).1.trans (distance_le w l.le)
  have y := mul_le_mul_of_nonneg_left m (abs_nonneg w.b)
  rw [←abs_mul] at y
  rw [show w.x.p (r^3)= -F w.x (r^3)-w.b*w.x.q (r^3) by unfold F;ring,add_mul]
  exact (abs_sub _ _).trans (add_le_add (by rw [abs_neg];exact k) y)

def spread := 5*w.error+33*|w.b|
def last (s : ℝ) := Real.exp (w.R*(s-w.R^3)/4)
theorem last_pos (s : ℝ) : 0<last w s := Real.exp_pos _
theorem spread_nn : 0≤spread w :=
  add_nonneg (mul_nonneg (by norm_num) w.error0) (by positivity)

theorem control (i : r ∈ Icc L w.R) : w.budget r+|w.b|≤5*q*last w (r^3)+spread w := by
  have a : Ray.slow r≤1 := one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ (w.box.one.trans i.1))
    |>.trans (by norm_num)
  have v := mul_le_mul_of_nonneg_left (w.fade_at i) (by
    have := w.box.height;positivity : 0≤5*q)
  have g := mul_le_mul_of_nonneg_left (Ray.fade_le (zero_le_one.trans w.box.one) i.1) w.error0
  unfold Arc.budget last spread
  linarith only [v,g,mul_le_mul_of_nonneg_left a (abs_nonneg w.b)]

end Departure

end

/-! ## A single exponential barrier for radial displacement -/

section

open Spiral
variable {a b L A q K s t r R B C m c : ℝ} {u : PeriodicSupportProfile a b L}
variable {w : Arc L A q K} {z : ℕ → Arc L A q K}

namespace Departure
variable (w : Arc L A q K)

def deficit (s : ℝ) := s-‖vec w.x s‖
def fence (s : ℝ) := 800*q^2/w.R*last w s+8*spread w^2*s

theorem fence_d (s : ℝ) :
    HasDerivAt (fence w) (200*q^2*last w s+8*spread w^2) s := by
  apply (((((((hasDerivAt_id' s).sub_const (w.R^3)).const_mul w.R).div_const 4).exp).const_mul
    (800*q^2/w.R)).add (hasDerivAt_const_mul _)).congr_deriv
  have h := w.pos
  unfold last
  field_simp
  ring

theorem square (i : r ∈ Icc L w.R) :
    4*(w.budget r+|w.b|)^2≤200*q^2*last w (r^3)+8*spread w^2 := by
  have e := last_pos w (r^3)
  have p := w.pos
  have n := zero_le_one.trans (w.box.one.trans i.1)
  have a : last w (r^3)≤1 := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos p.le (sub_nonpos.mpr (pow_le_pow_left₀ n i.2 3))) (by norm_num))
  have j := pow_le_pow_left₀ (show 0≤w.budget r+|w.b| from
    (abs_nonneg ((jet w.x r).c)).trans ((w.coordinate i (jet w.x r).parts.2.2).trans
      (le_add_of_nonneg_right (abs_nonneg _)))) (control w i) 2
  have k := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right e.le a) (sq_nonneg q)
  linarith only [k,j,sq_nonneg (5*q*last w (r^3)-spread w)]

theorem follows (i : r ∈ Icc L w.R) :
    ∃ u, HasDerivAt (deficit w) u (r^3) ∧ |u|≤200*q^2*last w (r^3)+8*spread w^2 := by
  have l := w.box.one.trans i.1
  have h : 0<r^3 := by positivity
  have t := radial_component w i
  have k := (le_abs_self _).trans (support_size w.x (r^3)).1
  have m : 0<‖vec w.x (r^3)‖ := by linarith only [k,t,h]
  exact ⟨_,(hasDerivAt_id' _).sub (radial_speed m),
    (quadratic_loss h t (normal_component w i)).trans (square w i)⟩

theorem tail :
    deficit w (w.R^3)≤deficit w (L^3)+800*q^2/w.R+8*spread w^2*w.R^3 := by
  have a := w.pos
  have b := zero_le_one.trans w.box.one
  have g : L^3≤w.R^3 := pow_le_pow_left₀ b w.order 3
  have k := Ray.envelope_diff (f:=deficit w) (g:=fence w) g (by
    intro t i
    obtain ⟨r,j,e⟩ := intermediate_value_Icc w.order (f:=fun r : ℝ => r^3)
      (by fun_prop) i
    subst t
    obtain ⟨v,h,l⟩ := follows w j
    exact ⟨_,_,h,fence_d w _,l⟩)
  have j : 0≤fence w (L^3) := by
    have := last_pos w (L^3)
    unfold fence
    positivity
  have t : last w (w.R^3)=1 := by simp [last]
  unfold fence at k j
  rw [t] at k
  linarith only [j,(abs_le.mp k).2]
end Departure

end

end Excess

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Excess.radial_speed
#print axioms ClosedSimilarity.Limits.Excess.quadratic_loss
#print axioms ClosedSimilarity.Limits.Excess.Departure.radial_component
#print axioms ClosedSimilarity.Limits.Excess.Departure.normal_component
#print axioms ClosedSimilarity.Limits.Excess.Departure.control
#print axioms ClosedSimilarity.Limits.Excess.Departure.tail
