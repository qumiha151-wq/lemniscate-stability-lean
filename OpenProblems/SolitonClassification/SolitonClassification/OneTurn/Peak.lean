import SolitonClassification.OneTurn.Excursion

/-! # A single excursion inequality for both sharp moments and the transition cost -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open ClosedSimilarity.Turning
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.OneTurn


variable {a b z H : ℝ} {k v A ψ g : ℝ → ℝ}

/-- Derivative energy as a continuous integral, with no differentiability
assumption on the positive-part function at zero. -/
theorem Lobe.parts (p : Lobe k a b) (j : Jet k v A) :
    J a b (fun t => dip k t*A t) = J a b (fun t => v t^2) := by
  rw [J_eq (g:=fun t => -(k t*A t)) p.ab
    (fun t h => by rw [dip_eq (p.neg t h),neg_mul]),J,J,intervalIntegral.integral_neg,
    intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun x _ => j.dk x) (fun x _ => j.dv x)
      (j.cv.intervalIntegrable ..) (j.ca.intervalIntegrable ..),p.left,p.right]
  simp only [sq,zero_mul,sub_zero,zero_sub,neg_neg]

/-- Integrate to the chosen point and back. Neither half must be monotone.
The function ψ may be constant zero beyond a prescribed threshold. -/
theorem Lobe.traverse (p : Lobe k a b) (j : Jet k v A) (hz : z∈Icc a b)
    (cψ : Continuous ψ) (zero : 0 ≤ J 0 (-k z) ψ) (cg : Continuous g)
    (cap : ∀ s ∈ Icc a b,ψ (-k s)^2 ≤ g s) :
    (2*J 0 (-k z) ψ)^2 ≤ J a b g * J a b (fun t => dip k t*A t) := by
  let u (s : ℝ) := ψ (-k s) * (-v s)
  have cu : Continuous u := (cψ.comp j.ck.neg).mul j.cv.neg
  have e (x y : ℝ) : J x y u=J (-k x) (-k y) ψ := by
    unfold J
    exact congrArg (· / tau) (intervalIntegral.integral_comp_mul_deriv
      (fun s _ => (j.dk s).neg) j.cv.neg.continuousOn cψ)
  have f := J_le hz.1 cu cu.abs (fun t _ => le_abs_self _)
  have m := J_le hz.2 cu.neg cu.abs (fun t _ => neg_le_abs _)
  have i : J z b (fun t => -u t)=J b z u := by
    rw [J,J,intervalIntegral.integral_neg,intervalIntegral.integral_symm b z,neg_neg]
  rw [e,p.left,neg_zero] at f
  change J z b (fun t => -u t) ≤ _ at m
  rw [i,e,p.right,neg_zero] at m
  have d : 2*J 0 (-k z) ψ ≤ J a b (fun t => |ψ (-k t)| * |v t|) := by
    have r := add_le_add f m
    rw [J_join cu.abs] at r
    simpa only [two_mul,u,abs_mul,abs_neg] using r
  have c := J_cs p.ab (cψ.comp j.ck.neg).abs j.cv.abs
  simp only [Function.comp_apply,Pi.neg_apply,sq_abs] at c
  rw [p.parts j]
  exact (pow_le_pow_left₀ (mul_nonneg two_pos.le zero) d 2).trans
    (c.trans (mul_le_mul_of_nonneg_right
      (J_le p.ab ((cψ.comp j.ck.neg).pow 2) cg cap) (J_nn p.ab (fun t _ => sq_nonneg _))))

def arc2 (H x : ℝ) := √(x*(H-x))
def arc4 (H x : ℝ) := √(x*(H^3-x^3))

theorem arc2_area (hp : 0 ≤ H) : J 0 H (arc2 H)=H^2/16 := by
  rcases hp.eq_or_lt with e|e
  · subst H;simp [J]
  let c := 2/H
  have cp : 0<c := by dsimp [c];positivity
  have endpt : c*H+(-1)=1 := by dsimp [c];field_simp;ring
  have point (x : ℝ) :
      arc2 H x=(H/2)*√(1-(c*x+(-1))^2) := by
    have rad : x*(H-x)=(H/2)^2*(1-(c*x+(-1))^2) := by dsimp [c];field_simp;ring
    rw [arc2,rad,sqrt_mul (sq_nonneg _),sqrt_sq (by positivity : 0≤H/2)]
  rw [J,show arc2 H = _ from funext point,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_add (f:=fun x=>√(1-x^2)) cp.ne' (-1),
    endpt,mul_zero,zero_add,integral_sqrt_one_sub_sq,smul_eq_mul,tau]
  dsimp [c]
  field_simp [pi_pos.ne']
  ring

theorem unit_quadrant : (∫ x in (0:ℝ)..1,√(1-x^2))=π/4 := by
  let f (x : ℝ) := √(1-x^2)
  have c : Continuous f := by unfold f;fun_prop
  have r := intervalIntegral.integral_comp_neg (a:=0) (b:=1) f
  simp only [neg_zero,f,neg_sq] at r
  have t := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    (c.intervalIntegrable (-1) 0) (c.intervalIntegrable 0 1)
  unfold f at t
  linarith only [t,r,integral_sqrt_one_sub_sq]

theorem quadrant {R : ℝ} (p : 0 < R) :
    (∫ x in (0:ℝ)..R,√(R^2-x^2))=π*R^2/4 := by
  have c (x : ℝ) : √(R^2-x^2) = R*√(1-(R⁻¹*x)^2) := by
    rw [show R^2-x^2=R^2*(1-(R⁻¹*x)^2) by field_simp,
      sqrt_mul (sq_nonneg _),sqrt_sq p.le]
  simp_rw [c]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (fun x => √(1-x^2)) (inv_ne_zero p.ne'),
    inv_mul_cancel₀ p.ne',mul_zero,unit_quadrant,smul_eq_mul,inv_inv]
  ring

/-- Consecutive changes of variables x = t² and y = t³ reduce the
fourth-moment area to an ordinary quadrant. -/
theorem arc4_area (hp : 0 ≤ H) : J 0 H (arc4 H)=H^3/12 := by
  rcases hp.eq_or_lt with e|e
  · subst H;simp [J]
  let R := √H
  have rp : 0 < R := sqrt_pos_of_pos e
  have eq : R^2=H := sq_sqrt hp
  let f (x : ℝ) := √((R^3)^2-x^2)
  have cf : Continuous f := by unfold f;fun_prop
  have ca : Continuous (arc4 H) := by unfold arc4;fun_prop
  have c₂ := intervalIntegral.integral_comp_mul_deriv (a:=0) (b:=R)
    (fun x _ => hasDerivAt_pow 2 x) (by fun_prop) ca
  have c₃ := intervalIntegral.integral_comp_mul_deriv (a:=0) (b:=R)
    (fun x _ => hasDerivAt_pow 3 x) (by fun_prop) cf
  norm_num [Function.comp_def,eq] at c₂ c₃
  have r (x : ℝ) (hx : x∈uIcc (0:ℝ) R) :
      arc4 H (x^2)*(2*x)= (2/3)*(f (x^3)*(3*x^2)) := by
    rw [uIcc_of_le rp.le] at hx
    rw [arc4,sqrt_mul (sq_nonneg _),sqrt_sq hx.1,←eq,show (R^2)^3=(R^3)^2 by ring,
      show (x^2)^3=(x^3)^2 by ring]
    unfold f;ring
  rw [J,←c₂,intervalIntegral.integral_congr r,intervalIntegral.integral_const_mul,c₃]
  unfold f
  rw [quadrant (pow_pos rp 3),tau,←eq]
  field_simp [pi_pos.ne']
  ring

end ClosedSimilarity.OneTurn

#print axioms ClosedSimilarity.OneTurn.Lobe.parts
#print axioms ClosedSimilarity.OneTurn.Lobe.traverse
#print axioms ClosedSimilarity.OneTurn.arc2_area
#print axioms ClosedSimilarity.OneTurn.arc4_area
