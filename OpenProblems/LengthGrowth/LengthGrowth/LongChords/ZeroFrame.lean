import LengthGrowth.LongChords.ActualRecovery

/-! # Finite bending identities at vanishing stress -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 512

namespace LengthGrowth.LongChords.Recovery.Material.Zero

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}

/-- One component in the regularized bending coordinate. The mass is positive,
but the stress may vanish. -/
structure Axis (K ε m : ℝ) where
  X : ℝ → ℝ
  T : ℝ → ℝ
  N : ℝ → ℝ
  g : ℝ → ℝ
  u : ℝ → ℝ
  p : ℝ → ℝ
  f : ℝ → ℝ
  q : ℝ → ℝ
  v : ℝ → ℝ
  scale : 0<ε
  small : ε≤1
  large : 1≤K
  length : total g≤K
  mass : 0<m
  upper : m≤K
  lower : 1/m≤K
  cg : Continuous g
  df : Differentiable ℝ f
  cf : Continuous (deriv f)
  loop : Periodic X
  pg : Periodic g
  pu : Periodic u
  pf : Periodic f
  pt : Periodic T
  pn : Periodic N
  pv : Periodic v
  pq : Periodic q
  du : ∀ x,HasDerivAt u (g x*p x/ε) x
  dp : ∀ x,HasDerivAt p (g x*(f x-u x*bend u x/ε)) x
  dt : ∀ x,HasDerivAt T (g x*u x*N x/ε) x
  dn : ∀ x,HasDerivAt N (-(g x*u x*T x)/ε) x
  dx : ∀ x,HasDerivAt X (g x*T x) x
  density : ∀ x,g x*(bend u x+ε^2)=m
  tangential : ∀ x,g x*m*q x=g x*p x*f x-ε*u x*deriv f x+m*v x
  dq : ∀ x,HasDerivAt q ((forcing g f u ε x-total (forcing g f u ε))/m) x
  boundT : ∀ x,|T x|≤1
  boundN : ∀ x,|N x|≤1
  boundU : ∀ x,|u x|≤K
  boundE : ∀ x,bend u x≤K
  boundP : ∀ x,|p x|≤K

namespace Axis
variable (w : Axis K ε m)
def energy := bend w.u
def square := stress2 w.u w.p
def inverse (x : ℝ) := (w.energy x*w.T x+w.p x*w.N x)/w.square x
def rotated (x : ℝ) := (w.energy x*w.N x-w.p x*w.T x)/w.square x
def leftFactor (x : ℝ) := (w.N x-2*w.p x*w.inverse x)/w.square x
def rightFactor (x : ℝ) := (-w.T x-2*w.p x*w.rotated x)/w.square x
def tangent (x : ℝ) := w.g x*w.T x
def stress (x : ℝ) := m*w.inverse x
def corrector (x : ℝ) := -w.u x*w.rotated x
def residual (x : ℝ) := ε*w.g x*(w.u x*w.f x*w.rightFactor x-ε*w.inverse x)
def U₀ (x : ℝ) := -(w.g x*((3*w.energy x+ε^2)*w.N x+2*w.p x*w.T x)*w.f x)/m
def U₁ (x : ℝ) := w.u x*w.T x*w.f x/m
def speed (x : ℝ) := -w.f x*w.N x+w.v x*w.T x
def cost := total (fun x => w.g x*w.f x^2)

theorem cu : Continuous w.u := continuous_iff_continuousAt.mpr fun x => (w.du x).continuousAt
theorem cp : Continuous w.p := continuous_iff_continuousAt.mpr fun x => (w.dp x).continuousAt
theorem ct : Continuous w.T := continuous_iff_continuousAt.mpr fun x => (w.dt x).continuousAt
theorem cn : Continuous w.N := continuous_iff_continuousAt.mpr fun x => (w.dn x).continuousAt
theorem ce : Continuous w.energy := (w.cu.pow 2).div_const _
theorem cs : Continuous w.square := (w.ce.pow 2).add (w.cp.pow 2)

def raw (x : ℝ) := w.energy x*w.T x+w.p x*w.N x

theorem pg' (x) : 0<w.g x :=
  pos_of_mul_pos_left ((w.density x).trans_gt w.mass) (by unfold bend;positivity)

theorem dE (x) : HasDerivAt w.energy (w.g x*w.u x*w.p x/ε) x := by
  convert! ((w.du x).pow 2).div_const 2 using 1
  norm_num
  ring

theorem dS (x) : HasDerivAt w.square (2*w.g x*w.p x*w.f x) x := by
  convert! ((w.dE x).pow 2).add ((w.dp x).pow 2) using 1
  norm_num
  unfold energy
  ring

theorem dw (x) : HasDerivAt (fun y => w.energy y*w.T y+w.p y*w.N y)
    (w.g x*w.f x*w.N x) x := by
  convert! ((w.dE x).mul (w.dt x)).add ((w.dp x).mul (w.dn x)) using 1
  unfold energy
  ring

theorem dj (x) : HasDerivAt (fun y => w.energy y*w.N y-w.p y*w.T y)
    (-(w.g x*w.f x*w.T x)) x := by
  convert! ((w.dE x).mul (w.dn x)).sub ((w.dp x).mul (w.dt x)) using 1
  unfold energy
  ring

theorem dU (x) : HasDerivAt w.U₁
    (((w.g x*w.p x/ε*w.T x+w.u x*(w.g x*w.u x*w.N x/ε))*w.f x+
      w.u x*w.T x*deriv w.f x)/m) x :=
  (((w.du x).mul (w.dt x)).mul (w.df x).hasDerivAt).div_const m

theorem exact_velocity (x) : w.speed x=w.q x*w.tangent x+w.U₀ x+ε*deriv w.U₁ x := by
  have k := congrArg (fun r => r*w.N x*w.f x) (w.density x)
  have l := congrArg (fun r => r*w.T x) (w.tangential x)
  have z := w.mass
  have y := w.scale
  rw [(w.dU x).deriv]
  unfold speed tangent U₀ energy bend
  unfold bend at k
  field_simp
  linarith only [k,l]

include w in
theorem nonneg : 0≤K := zero_le_one.trans w.large

theorem ebd (x) : |w.energy x|≤K := by
  rw [abs_of_nonneg (show 0≤w.energy x by unfold energy bend;positivity)]
  exact w.boundE x

theorem zbd (x) : |w.tangent x|≤w.g x := by
  rw [tangent,abs_mul,abs_of_pos (w.pg' x)]
  exact mul_le_of_le_one_right (w.pg' x).le (w.boundT x)

def charge (x : ℝ) := w.g x*(gain K*(|w.f x|+ε))

def weight (x : ℝ) := 2*(gain K)^2*(w.g x*(w.f x^2+ε^2))

include w in
theorem gain_pos : 0≤gain K := (j0 w.nonneg).trans (gains w.nonneg).2.1

theorem ch0 (x) : 0≤w.charge x := by
  have := w.pg' x
  have := w.gain_pos
  have := w.scale
  unfold charge
  positivity

theorem wt0 (x) : 0≤w.weight x := by
  have := w.pg' x
  unfold weight
  positivity

theorem prepay (x) : w.charge x^2≤w.g x*w.weight x := by
  have e : (|w.f x|+ε)^2≤2*(w.f x^2+ε^2) := by
    linarith only [sq_nonneg (|w.f x|-ε),sq_abs (w.f x)]
  unfold charge weight
  rw [mul_pow,mul_pow]
  linarith only [mul_le_mul_of_nonneg_left e (mul_nonneg (sq_nonneg (w.g x)) (sq_nonneg (gain K)))]

theorem single (x) (i : |y|≤gain K) :
    |w.g x*(y*w.f x)|≤w.charge x := by
  rw [abs_mul,abs_mul,abs_of_pos (w.pg' x)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul i (le_add_of_nonneg_right w.scale.le) (abs_nonneg _) w.gain_pos) (w.pg' x).le

theorem u0_bound (x) : |w.U₀ x|≤w.charge x := by
  let t := (3*w.energy x+ε^2)*w.N x+2*w.p x*w.T x
  have e : |t|≤3*K+1+2*K := by
    unfold t
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_mul,abs_of_pos (show (0:ℝ)<2 by norm_num)]
    apply add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (w.boundN x)).trans _)
      ((mul_le_of_le_one_right (by positivity) (w.boundT x)).trans _)
    · apply (abs_add_le _ _).trans
      rw [abs_mul,abs_of_pos (show (0:ℝ)<3 by norm_num),abs_pow,abs_of_pos w.scale]
      exact add_le_add (mul_le_mul_of_nonneg_left (w.ebd x) (by norm_num))
        (pow_le_one₀ w.scale.le w.small)
    · exact mul_le_mul_of_nonneg_left (w.boundP x) (by norm_num)
  rw [show w.U₀ x=w.g x*((-t/m)*w.f x) by change -(w.g x*t*w.f x)/m=_; ring]
  apply w.single
  rw [abs_div,abs_neg,abs_of_pos w.mass,div_eq_mul_one_div]
  have := w.nonneg
  exact (mul_le_mul e w.lower (by have := w.mass;positivity) (by positivity)).trans
    (gains w.nonneg).2.2.1

theorem u1_bound (x) : |w.U₁ x|≤w.charge x := by
  let k := w.u x*w.T x/m*((w.energy x+ε^2)/m)
  have i := w.mass
  have j := w.nonneg
  have z : |k|≤deflection K := by
    unfold k deflection
    rw [abs_mul,abs_div,abs_div,abs_mul,abs_of_pos i,div_eq_mul_one_div,div_eq_mul_one_div |w.energy x+ε^2|]
    apply mul_le_mul _ _ (by positivity) (by positivity)
    · exact mul_le_mul ((mul_le_of_le_one_right (abs_nonneg _) (w.boundT x)).trans
        (w.boundU x)) w.lower (by positivity) j
    · apply mul_le_mul _ w.lower (by positivity) (by positivity)
      apply (abs_add_le _ _).trans
      rw [abs_pow,abs_of_pos w.scale]
      exact add_le_add (w.ebd x) (pow_le_one₀ w.scale.le w.small)
  rw [show w.U₁ x=w.g x*(k*w.f x) by
    unfold U₁ k energy
    field_simp
    linear_combination -(w.u x*w.T x*w.f x) * w.density x]
  exact w.single _ (z.trans (gains j).2.2.2)

def base (x : ℝ) := w.g x*(w.f x^2+ε^2)

def drift := forcing w.g w.f w.u ε

theorem continuous_cost : Continuous fun x => w.g x*w.f x^2 := w.cg.mul (w.df.continuous.pow 2)

theorem continuous_base : Continuous w.base :=
  w.cg.mul ((w.df.continuous.pow 2).add continuous_const)

theorem continuous_drift : Continuous w.drift :=
  w.cg.mul ((w.df.continuous.pow 2).sub ((continuous_const.mul w.cu).mul w.df.continuous))

theorem cost_nonneg : 0≤w.cost :=
  intervalIntegral.integral_nonneg zero_le_one fun x _ => mul_nonneg (w.pg' x).le (sq_nonneg _)

theorem base_total : total w.base≤K*(w.cost+ε^2) := by
  rw [show w.base=(fun x => w.g x*w.f x^2+ε^2*w.g x) from funext fun x => by unfold base;ring,
    total_add w.continuous_cost (g:=fun x => ε^2*w.g x) (continuous_const.mul w.cg),total_scale]
  change w.cost+ε^2*total w.g≤_
  linarith only [mul_le_mul_of_nonneg_left w.length (sq_nonneg ε),
    mul_le_mul_of_nonneg_right w.large w.cost_nonneg]

theorem budget : total w.weight≤2*gain K^2*K*(w.cost+ε^2) := by
  change total (fun x => 2*gain K^2*w.base x)≤_
  rw [total_scale,mul_assoc (2*gain K^2)]
  exact mul_le_mul_of_nonneg_left w.base_total (by positivity)

theorem drift_pt (x) : |w.drift x|≤(1+K)*w.base x := by
  have i := w.scale
  have j := w.nonneg
  rw [drift,forcing,abs_mul,abs_of_pos (w.pg' x),base,mul_left_comm (1+K)]
  apply mul_le_mul_of_nonneg_left _ (w.pg' x).le
  apply (abs_sub _ _).trans
  rw [abs_of_nonneg (sq_nonneg (w.f x)),abs_mul,abs_mul,abs_of_pos i]
  linarith only [mul_le_mul_of_nonneg_left (w.boundU x) (mul_nonneg i.le (abs_nonneg (w.f x))),
    mul_le_mul_of_nonneg_left (show ε*|w.f x|≤w.f x^2+ε^2 by
      linarith only [sq_nonneg (ε-|w.f x|),sq_abs (w.f x),sq_nonneg (w.f x),sq_nonneg ε]) j,sq_nonneg ε]

theorem cq : Continuous (deriv w.q) := by
  rw [show deriv w.q=(fun x => (w.drift x-total w.drift)/m) from funext fun x => (w.dq x).deriv]
  exact (w.continuous_drift.sub continuous_const).div_const m

theorem q_periodic : Periodic (fun x => |deriv w.q x|) := by
  intro x
  dsimp only
  rw [(w.dq _).deriv,(w.dq x).deriv]
  simp only [forcing,w.pg x,w.pf x,w.pu x]

theorem abs_drift : total (fun x => |w.drift x|)≤(1+K)*K*(w.cost+ε^2) := by
  have i := w.nonneg
  apply (total_mon w.continuous_drift.abs (g:=fun x => (1+K)*w.base x)
    (continuous_const.mul w.continuous_base) w.drift_pt).trans
  rw [total_scale,mul_assoc]
  exact mul_le_mul_of_nonneg_left w.base_total (by positivity)

theorem variation : total (fun x => |deriv w.q x|)≤K*2*((1+K)*K)*(w.cost+ε^2) := by
  have i := w.nonneg
  have z := w.continuous_drift.abs
  have t (x) : |deriv w.q x|≤K*(|w.drift x|+|total w.drift|) := by
    rw [(w.dq x).deriv,abs_div,abs_of_pos w.mass,div_eq_mul_one_div,mul_comm]
    exact mul_le_mul w.lower (abs_sub _ _) (abs_nonneg _) i
  apply (total_mon w.cq.abs (g:=fun x => K*(|w.drift x|+|total w.drift|))
    (continuous_const.mul (z.add continuous_const)) t).trans
  rw [total_scale,total_add z (g:=fun _ => |total w.drift|) continuous_const,total_const]
  linarith only [mul_le_mul_of_nonneg_left w.abs_drift i,mul_le_mul_of_nonneg_left (total_abs w.drift) i]


theorem cU₀ : Continuous w.U₀ :=
  (((w.cg.mul ((((continuous_const.mul w.ce).add continuous_const).mul w.cn).add
    ((continuous_const.mul w.cp).mul w.ct))).mul w.df.continuous).neg).div_const _

theorem cU₁ : Continuous (deriv w.U₁) := by
  rw [show deriv w.U₁=(fun x =>
    ((w.g x*w.p x/ε*w.T x+w.u x*(w.g x*w.u x*w.N x/ε))*w.f x+
      w.u x*w.T x*deriv w.f x)/m) from funext fun x => (w.dU x).deriv]
  have a := ((w.cg.mul w.cp).div_const ε).mul w.ct
  have b := w.cu.mul (((w.cg.mul w.cu).mul w.cn).div_const ε)
  exact (((a.add b).mul w.df.continuous).add ((w.cu.mul w.ct).mul w.cf)).div_const _

theorem pw : Periodic w.weight := fun x => by simp only [weight,w.pg x,w.pf x]

theorem speed_loop : Periodic w.speed := fun x => by simp only [speed,w.pv x,w.pt x,w.pf x,w.pn x]

end Axis

end

end LengthGrowth.LongChords.Recovery.Material.Zero

#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Axis.exact_velocity
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Axis.variation
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Axis.dw
