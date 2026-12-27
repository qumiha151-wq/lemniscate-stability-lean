import LengthGrowth.LongChords.PhaseCorrector

/-! # Recovering the arclength oscillator and its phase bound from a Frenet frame -/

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

open Oscillation Oscillation.Rotor Planar
namespace Axis
variable (w : Axis c K ε m)

theorem momentum_loop : Periodic w.p := by
  intro x
  have j : HasDerivAt (fun t => w.u (t+1)) (w.g (x+1)*w.p (x+1)/ε) x := by
    simpa only [mul_one,Function.comp_def] using (w.du (x+1)).comp x ((hasDerivAt_id' x).add_const 1)
  rw [show (fun t => w.u (t+1))=w.u from funext w.pu,w.pg x] at j
  exact mul_left_cancel₀ (w.pg' x).ne' ((div_left_inj' w.scale.ne').mp (j.unique (w.du x)))

theorem stress_loop : Periodic w.stress := by
  intro x
  simp only [stress,inverse,energy,square,stress2,bend,w.pt x,w.pn x,w.pu x,w.momentum_loop x]

theorem stress_ct : Continuous w.stress :=
  continuous_iff_continuousAt.mpr fun x => (w.dV x).continuousAt

def arclength : ℝ ≃o ℝ := by
  have i : StrictMono (prim w.g) := strictMono_of_hasDerivAt_pos (prime w.cg) w.pg'
  have c : Continuous (prim w.g) :=
    continuous_iff_continuousAt.mpr fun t => (prime w.cg t).continuousAt
  have j := w.cg.intervalIntegrable 0 1 (μ:=volume)
  have a := w.pg.tendsto_atTop_intervalIntegral_of_pos' j w.pg' zero_lt_one
  have b := w.pg.tendsto_atBot_intervalIntegral_of_pos' j w.pg' zero_lt_one
  exact i.orderIsoOfSurjective (prim w.g) (c.surjective a b)

def label (s : ℝ) := w.arclength.symm s

theorem arc_left (x) : w.label (prim w.g x)=x := w.arclength.symm_apply_apply x
theorem arc_right (s) : prim w.g (w.label s)=s := w.arclength.apply_symm_apply s
theorem label_first : w.label 0=0 := by simpa [prim] using w.arc_left 0
theorem label_last : w.label (total w.g)=1 := w.arc_left 1

theorem len : 0<total w.g := by
  have a := w.arclength.strictMono (show (0:ℝ)<1 from zero_lt_one)
  change prim w.g 0<total w.g at a
  simpa [prim] using a

theorem dlabel (s) : HasDerivAt w.label (w.g (w.label s))⁻¹ s :=
  HasDerivAt.of_local_left_inverse w.arclength.symm.continuous.continuousAt
    (prime w.cg (w.label s)) (w.pg' _).ne' (Eventually.of_forall w.arc_right)

end Axis
end Frenet
end Recovery

end

/-! ## The arclength oscillator is obtained from the component data -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Frenet
variable {K : ℝ}

open Oscillation Oscillation.Rotor Planar
namespace Axis
variable (w : Axis c K ε m)

def arclengthState : State (total w.g) ε where
  u := w.u ∘ w.label
  p := w.p ∘ w.label
  force := w.f ∘ w.label
  len := w.len
  scale := w.scale
  pos := fun x => w.ps (w.label x)
  loopU := by
    rw [Function.comp_apply,Function.comp_apply,w.label_last,w.label_first]
    simpa only [zero_add] using w.pu 0
  loopP := by
    rw [Function.comp_apply,Function.comp_apply,w.label_last,w.label_first]
    simpa only [zero_add] using w.momentum_loop 0
  du := by
    intro x
    have i := w.pg' (w.label x)
    convert! (w.du (w.label x)).comp x (w.dlabel x) using 1
    simp only [Function.comp_apply]
    field_simp
  dp := by
    intro x
    have i := w.pg' (w.label x)
    have p := w.scale
    convert! (w.dp (w.label x)).comp x (w.dlabel x) using 1
    simp only [Function.comp_apply,bend]
    field_simp
  cont := w.df.continuous.comp w.arclength.symm.continuous

theorem label_derivative (s) :
    HasDerivAt w.label ((w.arclengthState.u s^2/2+ε^2)/m) s := by
  have i := w.density (w.label s)
  have p := w.pg' (w.label s)
  have v := w.mass
  convert! w.dlabel s using 1
  change (bend w.u (w.label s)+ε^2)/m=_
  field_simp
  linarith only [i]

theorem loss_eq : w.arclengthState.loss=w.cost := by
  have h : Continuous (fun x => w.arclengthState.force x^2) := w.arclengthState.cont.pow 2
  have l := intervalIntegral.integral_comp_mul_deriv (a:=(0:ℝ)) (b:=1)
    (fun x _ => prime w.cg x) w.cg.continuousOn h
  have b : (fun x => w.arclengthState.force (prim w.g x)^2*w.g x)=
      (fun x => w.g x*w.f x^2) := by
    funext x
    change w.f (w.label (prim w.g x))^2*w.g x=_
    rw [w.arc_left,mul_comm]
  simp only [Function.comp_apply] at l
  rw [b,show prim w.g 0=0 by simp [prim]] at l
  exact l.symm

end Axis
end Frenet
end Recovery

end

/-! ## Comparing the geometric phase to the integral in bending coordinates -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Frenet
variable {K : ℝ}

open Oscillation Oscillation.Rotor Planar
namespace Axis
variable (w : Axis c K ε m)

theorem root_low (x) : √c≤w.arclengthState.root x :=
  Real.sqrt_le_sqrt (w.positive (w.label x))

theorem root_inverse (i : 1/√c≤C) (x) : 1/w.arclengthState.root x≤C :=
  (one_div_le_one_div_of_le (Real.sqrt_pos.mpr w.threshold) (w.root_low x)).trans i

def geometric := ∫ s in 0..total w.g,w.arclengthState.root s

variable {w} {z₁ : Axis c K ε m}
variable (e₀ : w.Aligned z₁)
include e₀

theorem Aligned.radius (x) :
    Phase.Time.radius (w.stress (w.label x)) (z₁.stress (w.label x)) =
      m/w.arclengthState.root x^2 := by
  change √(Planar.N (w.stress (w.label x)) (z₁.stress (w.label x)))=_
  rw [e₀.dual,w.arclengthState.square,Real.sqrt_div (sq_nonneg _),Real.sqrt_sq w.mass.le]
  rfl

theorem Aligned.phase_identity :
    (∫ x in 0..total w.g,w.arclengthState.integrand x)=
      total (fun s => √(m*rad w.stress z₁.stress s)) :=
  w.arclengthState.substitution w.mass
    (by rw [w.label_last,w.label_first,zero_add]) w.label_derivative
    w.stress_ct z₁.stress_ct w.stress_loop z₁.stress_loop e₀.radius

theorem Aligned.phase_bound (o : Bounds C) (l : K≤C) (i : 1/√c≤C) :
    |mean*w.geometric-total (fun s => √(m*rad w.stress z₁.stress s))|≤
      ε*C^4*√(C*w.cost)+ε^2*C^2 := by
  rw [←e₀.phase_identity,←w.loss_eq]
  exact w.arclengthState.phase_error o (w.length.trans l) (w.root_inverse i)

end Axis
end Frenet
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Frenet.Axis.stress_loop
#print axioms LengthGrowth.LongChords.Recovery.Frenet.Axis.len
#print axioms LengthGrowth.LongChords.Recovery.Frenet.Axis.dlabel
#print axioms LengthGrowth.LongChords.Recovery.Frenet.Axis.label_derivative
#print axioms LengthGrowth.LongChords.Recovery.Frenet.Axis.loss_eq
#print axioms LengthGrowth.LongChords.Recovery.Frenet.Axis.Aligned.phase_identity
#print axioms LengthGrowth.LongChords.Recovery.Frenet.Axis.Aligned.phase_bound
