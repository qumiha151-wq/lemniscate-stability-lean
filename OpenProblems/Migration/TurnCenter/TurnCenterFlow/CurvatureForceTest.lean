import Migration.TurnWidthDisk
import LengthGrowth.ActualFlow.NashSharp

/-! # The curvature center on a closed curve and its normalized force test -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace MigrationGeometry.Flow.TurnCenter
namespace Actual

section
open LengthGrowth LengthGrowth.ActualFlow LengthGrowth.ActualFlow.ForwardImmersion
open Complex (I)
variable {c : ForwardImmersion} {n t s a b x y u v h k r : ℝ}

/-- A time slice with signed turning number n. We keep its physical length
and normalize curvature by its signed mean, even when the turn is negative. -/
structure Slice where
  c : ClosedFrenetCurve
  n : ℝ
  nz : n ≠ 0
  turns : (∫ y in 0..c.period, c.curvature y) = 2*π*n

namespace Slice

variable (p : Slice)

abbrev L := p.c.period
def rate := 2*π*p.n/p.L
def avg (g : ℝ → ℝ) := (∫ y in 0..p.L, g y) / p.L

theorem lp : 0 < p.L := p.c.period_pos
theorem wn : p.rate ≠ 0 := div_ne_zero (mul_ne_zero (by positivity) p.nz) p.lp.ne'
theorem wL : p.rate * p.L = 2*π*p.n := div_mul_cancel₀ _ p.lp.ne'
theorem abs_wL : |p.rate| * p.L = 2*π*|p.n| := by
  conv_lhs => rhs; rw [← abs_of_pos p.lp]
  rw [← abs_mul,p.wL,abs_mul,abs_of_pos (show 0<2*π by positivity)]

variable {g h : ℝ → ℝ}

theorem cong (i : ∀ y, g y = h y) : p.avg g = p.avg h := by rw [funext i]

theorem mono (cg : Continuous g) (ch : Continuous h) (i : ∀ y, g y ≤ h y) :
    p.avg g ≤ p.avg h :=
  div_le_div_of_nonneg_right (intervalIntegral.integral_mono_on p.lp.le
    (cg.intervalIntegrable _ _) (ch.intervalIntegrable _ _) (fun _ _ => i _)) p.lp.le

theorem avg_c (a : ℝ) : p.avg (fun _ => a) = a := by
  rw [avg,intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  field_simp [p.lp.ne']

theorem avg_add (cg : Continuous g) (ch : Continuous h) :
    p.avg (fun y => g y+h y) = p.avg g + p.avg h := by
  unfold avg
  rw [intervalIntegral.integral_add (cg.intervalIntegrable _ _) (ch.intervalIntegrable _ _),add_div]

theorem avg_sub (cg : Continuous g) (ch : Continuous h) :
    p.avg (fun y => g y-h y) = p.avg g - p.avg h := by
  unfold avg
  rw [intervalIntegral.integral_sub (cg.intervalIntegrable _ _) (ch.intervalIntegrable _ _),sub_div]

theorem avg_mul (a : ℝ) (g : ℝ → ℝ) :
    p.avg (fun y => a*g y) = a*p.avg g := by
  unfold avg
  rw [intervalIntegral.integral_const_mul,mul_div_assoc]

theorem cs (cg : Continuous g) (ch : Continuous h) :
    p.avg (fun y => g y*h y)^2 ≤ p.avg (fun y => g y^2)*p.avg (fun y => h y^2) := by
  unfold avg
  rw [div_pow,div_mul_div_comm,←sq]
  exact div_le_div_of_nonneg_right
    (LengthGrowth.interval_integral_mul_sq_le cg ch p.lp.le) (sq_nonneg _)

theorem nn (i : ∀ y, 0 ≤ g y) : 0 ≤ p.avg g :=
  div_nonneg (intervalIntegral.integral_nonneg_of_forall p.lp.le i) p.lp.le

theorem zero_deriv (per : Function.Periodic g p.L)
    (d : ∀ y, HasDerivAt g (h y) y) (ch : Continuous h) : p.avg h = 0 := by
  have j := per 0
  rw [zero_add] at j
  rw [avg,intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y _ => d y) (ch.intervalIntegrable _ _),j,sub_self,zero_div]

end Slice

end

/-! ## Curvature, forces and dimensionless moments -/

section
open LengthGrowth LengthGrowth.ActualFlow LengthGrowth.ActualFlow.ForwardImmersion
open Complex (I)
variable {c : ForwardImmersion} {n s a b x y k r : ℝ}
namespace Slice
variable (p : Slice) {e : ℂ}


def u (s : ℝ) := p.c.curvature s / p.rate - 1
def v (s : ℝ) := p.c.curvature₁ s / p.rate^2
def f (s : ℝ) := p.c.force s / p.rate^3
def g (s : ℝ) := 3 - p.u s
def t := √(p.avg (fun s => p.u s^2))
def Q := p.avg (fun s => p.v s^2)
def J := p.avg (fun s => p.u s^4)

@[fun_prop] theorem cu : Continuous p.u :=
  (p.c.curvature_continuous.div_const _).sub continuous_const
@[fun_prop] theorem cv : Continuous p.v :=
  p.c.curvature₁_continuous.div_const _
@[fun_prop] theorem cf : Continuous p.f :=
  p.c.force_continuous.div_const _
@[fun_prop] theorem cg : Continuous p.g := continuous_const.sub p.cu

theorem du (s : ℝ) : HasDerivAt p.u (p.rate*p.v s) s := by
  apply (((p.c.curvature_deriv s).div_const p.rate).sub_const 1).congr_deriv
  unfold v
  field_simp [p.wn]

theorem ku (s : ℝ) : p.c.curvature s = p.rate*(1+p.u s) := by
  unfold u
  field_simp [p.wn]
  ring

theorem t0 : 0 ≤ p.t := Real.sqrt_nonneg _
theorem t2 : p.avg (fun s => p.u s^2) = p.t^2 :=
  (Real.sq_sqrt (p.nn (fun s => sq_nonneg (p.u s)))).symm
theorem Q0 : 0 ≤ p.Q := p.nn (fun _ => sq_nonneg _)
theorem J0 : 0 ≤ p.J := p.nn (fun _ => by positivity)

theorem u_avg : p.avg p.u = 0 := by
  have i : p.avg p.c.curvature = p.rate := by rw [avg,p.turns];rfl
  rw [p.cong p.ku,p.avg_mul,p.avg_add continuous_const p.cu,p.avg_c] at i
  exact (mul_eq_zero.mp (show p.rate*p.avg p.u=0 by linarith only [i])).resolve_left p.wn

theorem g2 : p.avg (fun s => p.g s^2) = 9 + p.t^2 := by
  have e (s) : p.g s^2 = 9-6*p.u s+p.u s^2 := by unfold g;ring
  rw [p.cong e]
  simp (disch:=fun_prop) only [avg_add,avg_sub,avg_mul,avg_c,u_avg,t2]
  ring

end Slice

end

/-! ## Mean turning, bending and dissipation -/

section
open LengthGrowth LengthGrowth.ActualFlow LengthGrowth.ActualFlow.ForwardImmersion
open Complex (I)
variable {c : ForwardImmersion} {n s a b x y k r : ℝ}
namespace Slice
variable (p : Slice) {e : ℂ}


theorem bending :
    2*p.c.energy = p.L * p.rate^2 * (1+p.t^2) := by
  have e (s) : p.c.curvature s^2 =
      p.rate^2*(1+2*p.u s+p.u s^2) := by rw [p.ku];ring
  have z := p.cong e
  simp (disch:=fun_prop) only [avg_mul,avg_add,avg_c,u_avg,t2] at z
  rw [avg,div_eq_iff p.lp.ne'] at z
  unfold ClosedFrenetCurve.energy
  unfold L at *
  linarith only [z]

theorem excess :
    2*p.c.energy*p.L - (2*π*p.n)^2 = 4*π^2*(p.n^2*p.t^2) := by
  rw [p.bending]
  have i := congrArg (fun x : ℝ => x^2) p.wL
  linear_combination (1+p.t^2)*i

theorem dissipation :
    p.c.dissipation = p.L*p.rate^6*p.avg (fun s => p.f s^2) := by
  have e (s) : p.c.force s^2 = p.rate^6*p.f s^2 := by
    unfold f
    field_simp [p.wn]
  have z := p.cong e
  rw [p.avg_mul,avg,div_eq_iff p.lp.ne'] at z
  unfold ClosedFrenetCurve.dissipation
  rw [show p.c.period=p.L from rfl,z]
  ring

end Slice

end

/-! ## Eliminating the signed cubic term from the force test -/

section
open LengthGrowth LengthGrowth.ActualFlow LengthGrowth.ActualFlow.ForwardImmersion
open Complex (I)
variable {c : ForwardImmersion} {n s a b x y k r : ℝ}
namespace Slice
variable (p : Slice) {e : ℂ}


theorem force_pair :
    p.avg (fun s => p.g s*p.f s) = 3/2 + 3*p.t^2 + p.Q - p.J/2 := by
  have e (s) : p.g s*p.f s =
      (3/2 + 4*p.u s + 3*p.u s^2 - (1/2)*p.u s^4) +
      (4/p.rate^3)*(p.c.force s-(1/2)*p.c.curvature s^3) +
      (1/p.rate^4)*((1/2)*p.c.curvature s^4-p.c.curvature s*p.c.force s) := by
    unfold g u f
    field_simp [p.wn]
    ring
  have z := p.cong e
  have ck := p.c.curvature_continuous
  have cf := p.c.force_continuous
  have y : p.avg (fun s => p.c.force s-(1/2)*p.c.curvature s^3)=0 := by
    rw [avg,intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable;fun_prop)
      (by apply Continuous.intervalIntegrable;fun_prop),intervalIntegral.integral_const_mul,
      L,p.c.bending_force_mean]
    ring
  have w : (1/p.rate^4)*p.avg (fun s => (1/2)*p.c.curvature s^4-p.c.curvature s*p.c.force s)=p.Q := by
    have b (s) : p.v s^2 = (1/p.rate^4)*p.c.curvature₁ s^2 := by
      unfold v
      field_simp [p.wn]
    rw [Q,p.cong b,p.avg_mul]
    congr 1
    rw [avg,avg,intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable;fun_prop)
      (by apply Continuous.intervalIntegrable;fun_prop),intervalIntegral.integral_const_mul,L]
    congr 1
    change _ = p.c.curvatureGradientSquare
    rw [p.c.curvature_gradient_identity]
    ring
  rw [z,p.avg_add (by fun_prop) (by fun_prop),
    p.avg_add (by fun_prop) (by fun_prop),p.avg_mul (4/p.rate^3),y,p.avg_mul (1/p.rate^4),w]
  simp (disch:=fun_prop) only [avg_mul,avg_add,avg_sub,avg_c,u_avg,t2,J]
  ring

end Slice

end

/-! ## The sharp signed fourth moment at nonzero turning -/

section
open LengthGrowth LengthGrowth.ActualFlow LengthGrowth.ActualFlow.ForwardImmersion
open Complex (I)
variable {c : ForwardImmersion} {n s a b x y k r : ℝ}
namespace Slice
variable (p : Slice) {e : ℂ}


theorem u_per : Function.Periodic p.u p.L := by
  intro s
  rw [u,u,L,p.c.curvature_periodic s]

theorem v_per : Function.Periodic p.v p.L := by
  intro s
  rw [v,v,L,p.c.curvature₁_periodic s]

theorem mass (w : ℝ → ℝ) : (∫ s in 0..p.L, w s) = p.L*p.avg w := by
  rw [avg,mul_div_cancel₀ _ p.lp.ne']

theorem moment :
    ∃ z : ℝ, 0 ≤ z ∧ p.J = z*p.t^4 ∧
      (3*z^2 + 4*π*z + 3)*p.t^2 ≤ 4*π^2*p.n^2*p.Q := by
  have c : Continuous (fun s => p.rate*p.v s) := by fun_prop
  have a : Function.Periodic (fun s => p.rate*p.v s) p.L := by
    intro s;exact congrArg (p.rate * ·) (p.v_per s)
  have u : (∫ s in 0..p.L, p.u s) = 0 := by rw [p.mass,p.u_avg,mul_zero]
  have v : (∫ s in 0..p.L, p.u s^2) = p.L*p.t^2 := by rw [p.mass,p.t2]
  have j : (∫ s in 0..p.L, p.u s^4) = p.L*p.J := p.mass _
  rcases p.t0.eq_or_lt with h | h
  · have w := BendingSublevel.periodic_fourth_moment p.lp p.du c p.u_per a u
    rw [v,j,←h] at w
    have z : p.L*p.J = 0 := by nlinarith only [w,sq_nonneg (p.L*p.J)]
    have k := (mul_eq_zero.mp z).resolve_left p.lp.ne'
    refine ⟨0,le_rfl,by rw [k,zero_mul],?_⟩
    rw [←h]
    have := p.Q0
    simpa using (show 0 ≤ 4*π^2*p.n^2*p.Q by positivity)
  have l := p.lp
  have i := BendingSublevel.periodic_moment_deficit p.lp p.du c p.u_per a u
    (by rw [v]; positivity)
  dsimp only at i
  let z := p.J/p.t^4
  refine ⟨z,div_nonneg p.J0 (by positivity), (div_mul_cancel₀ _ (by positivity)).symm,?_⟩
  have w : (∫ s in 0..p.L, (p.rate*p.v s)^2) = p.L*(p.rate^2*p.Q) := by
    simp_rw [mul_pow]
    rw [p.mass,p.avg_mul];rfl
  rw [v,j,w,show p.L*(p.L*p.J)/(p.L*p.t^2)^2=z by unfold z;field_simp] at i
  rw [show p.L^2*(p.L*(p.rate^2*p.Q))/(p.L*p.t^2) = 4*π^2*p.n^2*p.Q/p.t^2 by
    calc
      _ = (p.rate*p.L)^2*p.Q/p.t^2 := by field_simp
      _ = _ := by rw [p.wL];ring] at i
  exact (le_div_iff₀ (by positivity)).mp i

end Slice

end

/-! ## Force lower bounds for the two disk criteria -/

section
open LengthGrowth LengthGrowth.ActualFlow LengthGrowth.ActualFlow.ForwardImmersion
open Complex (I)
variable {c : ForwardImmersion} {n s a b x y k r : ℝ}
namespace Slice
variable (p : Slice) {e : ℂ}


theorem many_force (b : |p.n| *p.t^2 ≤ 5/4) :
    3/2*(1+p.t^2) ≤ p.avg (fun s => p.g s*p.f s) := by
  obtain ⟨z,z0,j,i⟩ := p.moment
  have k := fourth_width (show 0≤|p.n| *p.t^2 by positivity) b (t:=p.t) (z:=z/|p.n|)
    (Q:=p.Q) (by
      rw [div_pow,sq_abs,←mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀
        (sq_pos_of_ne_zero p.nz)]
      linarith only [i,mul_nonneg (show 0≤4*π*z+3 by positivity) (sq_nonneg p.t)])
  rw [p.force_pair,j]
  rw [show |p.n| *p.t^2*(z/|p.n|)*p.t^2=z*p.t^4 by field_simp [abs_ne_zero.mpr p.nz]] at k
  linarith only [k]

theorem one_force (e : |p.n| = 1) (b : p.t ≤ 14/25)
    (d : ((99/50)*p.t)^2 ≤ p.Q) :
    3/2+6*p.t^2 ≤ p.avg (fun s => p.g s*p.f s) := by
  obtain ⟨z,z0,j,i⟩ := p.moment
  rw [←sq_abs p.n,e,one_pow,mul_one] at i
  have ub : 4*π^2 ≤ 40 := by linarith only [pow_le_pow_left₀ pi_pos.le pi_lt_d2.le 2]
  have a : 45*z-88 ≤ 3*z^2+4*π*z+3 := by
    nlinarith only [sq_nonneg (2*z-11),mul_le_mul_of_nonneg_right pi_gt_three.le z0]
  have k := (mul_le_mul_of_nonneg_right a (sq_nonneg p.t)).trans
    (i.trans (mul_le_mul_of_nonneg_right ub p.Q0))
  have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p.t0 b 2)
    (show 0≤z*p.t^2 by positivity)
  rw [p.force_pair,j]
  linarith only [k,h,d,sq_nonneg p.t]

end Slice

end

end Actual

end MigrationGeometry.Flow.TurnCenter

#print axioms MigrationGeometry.Flow.TurnCenter.Actual.Slice.cs
#print axioms MigrationGeometry.Flow.TurnCenter.Actual.Slice.u_avg
#print axioms MigrationGeometry.Flow.TurnCenter.Actual.Slice.g2
#print axioms MigrationGeometry.Flow.TurnCenter.Actual.Slice.bending
#print axioms MigrationGeometry.Flow.TurnCenter.Actual.Slice.excess
#print axioms MigrationGeometry.Flow.TurnCenter.Actual.Slice.dissipation
#print axioms MigrationGeometry.Flow.TurnCenter.Actual.Slice.force_pair
#print axioms MigrationGeometry.Flow.TurnCenter.Actual.Slice.moment
#print axioms MigrationGeometry.Flow.TurnCenter.Actual.Slice.many_force
#print axioms MigrationGeometry.Flow.TurnCenter.Actual.Slice.one_force
