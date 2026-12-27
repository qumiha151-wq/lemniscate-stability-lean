import LengthGrowth.LongChords.CenteredModes

/-! # Subarc estimates in the bending coordinate -/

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

open Oscillation Oscillation.Rotor Oscillation.Rotor.Modes
namespace Axis
variable {B : ℝ} {H : ℝ → ℝ → ℝ} (w : Axis c K ε m)

def root (x) := √(√(w.square x))
def orbitValue (H : ℝ → ℝ → ℝ) (x : ℝ) :=
  H (w.u x/w.root x) (w.p x/w.root x^2)
def oscillation (H : ℝ → ℝ → ℝ) (x : ℝ) := w.g x*w.root x*w.orbitValue H x
theorem root_pos (x) : 0<w.root x := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (w.ps x))
theorem root_ct : Continuous w.root := w.cs.sqrt.sqrt
theorem orbitValue_ct (a : Centered H) : Continuous (w.orbitValue H) :=
  a.ct.comp ((w.cu.div w.root_ct (fun x => (w.root_pos x).ne')).prodMk
    (w.cp.div (w.root_ct.pow 2) (fun x => pow_ne_zero _ (w.root_pos x).ne')))
theorem oscillation_ct (a : Centered H) : Continuous (w.oscillation H) :=
  (w.cg.mul w.root_ct).mul (w.orbitValue_ct a)

theorem root_eq (x) : w.arclengthState.root (prim w.g x)=w.root x := by
  simp only [State.root,State.sqNorm,arclengthState,Function.comp_apply,w.arc_left]
  rfl
theorem signal_eq (H x) :
    signal w.arclengthState H (prim w.g x)=w.orbitValue H x := by
  rw [signal,State.mark,State.rate,w.root_eq]
  simp only [arclengthState,Function.comp_apply,w.arc_left,orbitValue]
theorem integration (a : Centered H) (x) :
    prim (w.oscillation H) x=∫ y in 0..prim w.g x,
      w.arclengthState.root y*signal w.arclengthState H y := by
  have h : Continuous (fun y => w.arclengthState.root y*signal w.arclengthState H y) :=
    w.arclengthState.cr.mul (signal_ct _ a)
  have d := intervalIntegral.integral_comp_mul_deriv (a:=(0:ℝ)) (b:=x)
    (fun t _ => prime w.cg t) w.cg.continuousOn h
  simp only [Function.comp_apply,w.root_eq,w.signal_eq,show prim w.g 0=0 by simp [prim]] at d
  rw [←d]
  unfold prim oscillation
  simp only [mul_assoc,mul_comm (w.g _)]
end Axis
end Frenet
end Recovery

end

/-! ## The subarc error in the bending coordinate -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Frenet
variable {K : ℝ}

open Oscillation Oscillation.Rotor Oscillation.Rotor.Modes
namespace Axis
variable {B : ℝ} {H : ℝ → ℝ → ℝ} (w : Axis c K ε m)

theorem small_arc (a : Centered H) (q : ∀ t,|a.Q t|≤B)
    (l : ∀ t,|H (orbit t) (momentum t)|≤B) (b : 0≤B)
    (o : Bounds C) (k : 1/√c≤C) (i : x∈Icc 0 1) :
    |prim (w.oscillation H) x|≤ε*(2*B+C^3*B*√(K*w.cost)) := by
  have h : prim w.g x∈Icc 0 (total w.g) :=
    ⟨(show prim w.g 0=0 by simp [prim]).symm.trans_le (w.arclength.monotone i.1),
      w.arclength.monotone i.2⟩
  rw [w.integration a,←w.loss_eq]
  exact estimate _ a q l b o (w.root_inverse k) w.length h

theorem amplitude (l : ∀ t,|H (orbit t) (momentum t)|≤B) (x) :
    |w.orbitValue H x|≤B := by
  obtain ⟨φ,_,d,e,_⟩ := w.arclengthState.phase
  rw [←w.signal_eq,signal,d,e]
  exact l _
end Axis
end Frenet
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Frenet.Axis.root_pos
#print axioms LengthGrowth.LongChords.Recovery.Frenet.Axis.root_ct
#print axioms LengthGrowth.LongChords.Recovery.Frenet.Axis.orbitValue_ct
#print axioms LengthGrowth.LongChords.Recovery.Frenet.Axis.oscillation_ct
#print axioms LengthGrowth.LongChords.Recovery.Frenet.Axis.root_eq
#print axioms LengthGrowth.LongChords.Recovery.Frenet.Axis.signal_eq
#print axioms LengthGrowth.LongChords.Recovery.Frenet.Axis.integration
#print axioms LengthGrowth.LongChords.Recovery.Frenet.Axis.small_arc
#print axioms LengthGrowth.LongChords.Recovery.Frenet.Axis.amplitude
