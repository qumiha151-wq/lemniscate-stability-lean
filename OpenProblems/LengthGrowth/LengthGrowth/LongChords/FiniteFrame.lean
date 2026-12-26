import LengthGrowth.LongChords.StressMajorants

/-! # The averaged-chord inputs from the Frenet equations -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace LengthGrowth
namespace LongChords

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Frenet
variable {K : ℝ}
namespace Axis
variable (w : Axis c K ε m)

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

end Axis
end Frenet
end Recovery

end

/-! ## The variation of the transport coefficient -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Frenet
variable {K : ℝ}
namespace Axis
variable (w : Axis c K ε m)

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

end Axis
end Frenet
end Recovery

end

/-! ## Continuity and period of the frame data -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Frenet
variable {K : ℝ}
namespace Axis
variable (w : Axis c K ε m)

theorem cA : Continuous w.inverse := ((w.ce.mul w.ct).add (w.cp.mul w.cn)).div w.cs
  (fun x => (w.ps x).ne')
theorem cL : Continuous w.rotated := ((w.ce.mul w.cn).sub (w.cp.mul w.ct)).div w.cs
  (fun x => (w.ps x).ne')
theorem cP : Continuous w.leftFactor := (w.cn.sub ((continuous_const.mul w.cp).mul w.cA)).div w.cs
  (fun x => (w.ps x).ne')
theorem cQ : Continuous w.rightFactor := (w.ct.neg.sub ((continuous_const.mul w.cp).mul w.cL)).div w.cs
  (fun x => (w.ps x).ne')
theorem cB : Continuous (deriv w.corrector) := by
  simp_rw [show deriv w.corrector=(fun x => -(w.g x*w.p x/ε)*w.rotated x+
    (-w.u x)*(w.g x*w.f x*w.rightFactor x)) from funext fun x => (w.dB x).deriv]
  exact ((((w.cg.mul w.cp).div_const _).neg).mul w.cL).add
    (w.cu.neg.mul ((w.cg.mul w.df.continuous).mul w.cQ))
theorem cV : Continuous (deriv w.stress) := by
  rw [show deriv w.stress=(fun x => m*(w.g x*w.f x*w.leftFactor x)) from funext fun x => (w.dV x).deriv]
  exact continuous_const.mul ((w.cg.mul w.df.continuous).mul w.cP)

theorem cR : Continuous w.residual :=
  (continuous_const.mul w.cg).mul (((w.cu.mul w.df.continuous).mul w.cQ).sub (continuous_const.mul w.cA))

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
end Frenet
end Recovery

end

/-! ## Construction of the finite-frequency frame -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Frenet
variable {K : ℝ}

def price (c K : ℝ) :=
  max 1 (max (15*K^2/c^3) (max (K*jBound K) (max (2*gain K^2*K) (K*2*((1+K)*K)))))

namespace Axis
variable (w : Axis c K ε m)

def frame (z : price c K≤C) (r : h∈Icc ε 1) : Frame h ε C (C*(w.cost+ε^2)) := by
  simp only [price,max_le_iff] at z
  have z₁ := z.1
  have z₂ := z.2.1
  have z₃ := z.2.2.1
  have z₄ := z.2.2.2.1
  have z₅ := z.2.2.2.2
  have e := add_nonneg w.cost_nonneg (sq_nonneg ε)
  exact {
    ep := w.scale
    rad := r.1
    small := r.2
    bound := z₁
    X := w.X
    Z := w.tangent
    V := w.stress
    B := w.corrector
    R := w.residual
    q := w.q
    U₀ := w.U₀
    U₁ := w.U₁
    g := w.g
    r := w.charge
    a := w.weight
    xper := w.loop
    aper := w.pw
    trper := w.q_periodic
    cZ := w.cg.mul w.ct
    cB := w.cB
    cV := w.cV
    cR := w.cR
    cq := w.cq
    c₀ := w.cU₀
    c₁ := w.cU₁
    cg := w.cg
    cr := w.cg.mul (continuous_const.mul (w.df.continuous.abs.add continuous_const))
    ca := continuous_const.mul w.continuous_base
    dx := w.dx
    dB := fun x => (w.dB x).differentiableAt
    dV := fun x => (w.dV x).differentiableAt
    dq := fun x => (w.dq x).differentiableAt
    du := fun x => (w.dU x).differentiableAt
    tangent := w.exact_tangent
    c0 := fun x => (w.pg' x).le
    r0 := w.ch0
    a0 := w.wt0
    cost := w.prepay
    mass := fun x => (w.measure.avg_bound w.upper r.1 x).trans z₂
    budget := w.budget.trans (mul_le_mul_of_nonneg_right z₄ e)
    transport := w.variation.trans (mul_le_mul_of_nonneg_right z₅ e)
    zbd := w.zbd
    vbd := fun x => (w.vbd x).trans z₃
    bbd := fun x => (w.bbd x).trans z₃
    slope := w.v_slope
    error := w.r_bound
    ub0 := w.u0_bound
    ub1 := w.u1_bound
  }

theorem data (z : price c K≤C) (r : h∈Icc ε 1) :
    ∃ s : Frame h ε C (C*(w.cost+ε^2)),w.X=s.X ∧ w.speed=s.speed ∧ w.stress=s.V ∧
      Periodic s.q ∧ Periodic s.speed := by
  have e : w.speed=(w.frame z r).speed := funext w.exact_velocity
  exact ⟨w.frame z r,rfl,e,rfl,w.pq,e ▸ w.speed_loop⟩

end Axis

end Frenet
end Recovery

end

/-! ## Inserting the Frenet variables into the sequence argument -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Frenet
variable {K : ℝ}
open Evolution Evolution.Sequence
variable {E₁ D₁ : ℝ → ℝ} {F U J : ℝ → ℝ → ℝ}

structure Realizes (a b c K ε : ℝ) (D₁ : ℝ → ℝ) (F U J : ℝ → ℝ → ℝ) : Prop where
  flow : ∃ I : Set ℝ,Icc a b ⊆ I ∧ Family I F U
  data : ∀ t∈Icc a b,∃ m,∃ w : Axis c K ε m,
    D₁ t=w.cost ∧ F t=w.X ∧ U t=w.speed ∧ J t=w.stress

theorem Realizes.slab (i : Realizes a b c K ε D₁ F U J) (l : price c K≤C)
    (r : Cost a b ε C E₁ D₁) : Slab a b ε C E₁ D₁ F U J := by
  refine ⟨r,i.flow,?_⟩
  intro t u h k
  obtain ⟨m,w,e,f,g,j⟩ := i.data _ u
  rw [e,f,g,j]
  exact w.data l k

variable {e₁ : ℕ → ℝ} {E₂ D₂ : ℕ → ℝ → ℝ} {F₂ U₂ J₂ : ℕ → ℝ → ℝ → ℝ}
  {m₁ : ℝ → ℝ}

theorem limits (i : ∀ n,Realizes a b c K (e₁ n) (D₂ n) (F₂ n) (U₂ n) (J₂ n))
    (l : price c K≤C) (r : Regime a b C e₁ E₂ D₂ m₁) :
    Limit a b C e₁ E₂ D₂ m₁ F₂ U₂ J₂ :=
  ⟨r,fun n => (i n).slab l (r.cost n)⟩

end Frenet
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Frenet.Axis.budget
#print axioms LengthGrowth.LongChords.Recovery.Frenet.Axis.drift_pt
#print axioms LengthGrowth.LongChords.Recovery.Frenet.Axis.variation
#print axioms LengthGrowth.LongChords.Recovery.Frenet.Axis.speed_loop
#print axioms LengthGrowth.LongChords.Recovery.Frenet.Axis.data
#print axioms LengthGrowth.LongChords.Recovery.Frenet.Realizes.slab
#print axioms LengthGrowth.LongChords.Recovery.Frenet.limits
