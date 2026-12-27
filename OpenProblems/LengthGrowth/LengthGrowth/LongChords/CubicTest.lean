import LengthGrowth.LongChords.CubicDivergence

/-! # The moving periodic test in material coordinates -/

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
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

namespace Label
variable {P ξ : ℝ}

open Frenet
variable {P ξ : ℝ}

open Oscillation.Rotor.Moments
namespace Cubic
variable {ρ p r r' φ φ' φ'' u f a m h h' h'' ε q : ℝ}

structure Test where
  value : ℝ → ℝ
  d : ℝ → ℝ
  dd : ℝ → ℝ
  first : ∀ t,HasDerivAt value (d t) t
  second : ∀ t,HasDerivAt d (dd t) t
  continuous : Continuous dd
  pv : Periodic value
  pd : Periodic d

namespace Test
variable (w : Test)
theorem cv : Continuous w.value := continuous_iff_continuousAt.mpr fun t => (w.first t).continuousAt
theorem cd : Continuous w.d := continuous_iff_continuousAt.mpr fun t => (w.second t).continuousAt
end Test

def coord (a₀ : Sample P ε) (ξ x) := a₀.density.code x+ξ

structure Row (P ε : ℝ) where
  sample : Sample P ε
  lane : sample.Component
  offset : ℝ
  gradF : ℝ → ℝ
  next : ℝ → ℝ
  first : ∀ x,HasDerivAt sample.f (sample.ρ x/ε*gradF x) x
  second : ∀ x,HasDerivAt gradF (sample.ρ x/ε*next x) x
  periodic : Function.Periodic gradF P
  cont : Continuous next

namespace Row
variable (z : Row P ε) (k₀ : Jet) (w : Test)

def angle (x : ℝ) : Pair := (z.lane.T x,z.lane.N x)
def labelY := coord z.sample z.offset
def invM := (z.sample.density.mass)⁻¹

theorem rotate (x) : Rotates z.angle (z.sample.ρ x/ε*z.sample.u x) x := by
  constructor
  · apply (z.lane.dt x).congr_deriv
    rw [angle]
    ring
  · apply (z.lane.dn x).congr_deriv
    rw [angle]
    ring

theorem angle_ct : Continuous z.angle := by
  apply Continuous.prodMk
  · exact continuous_iff_continuousAt.mpr fun t => (z.lane.dt t).continuousAt
  · exact continuous_iff_continuousAt.mpr fun t => (z.lane.dn t).continuousAt

theorem coord_ct : Continuous z.labelY := z.sample.density.cc.add continuous_const
theorem cgrad : Continuous z.gradF :=
  continuous_iff_continuousAt.mpr fun t => (z.second t).continuousAt

theorem dy (x) : HasDerivAt z.labelY
    (z.sample.ρ x/ε*(ε*z.invM*(z.sample.u x^2/2+ε^2))) x := by
  apply ((z.sample.density.slope x).add_const z.offset).congr_deriv
  have p := z.sample.high
  simp only [invM,Sample.density,Sample.mu,bend]
  field_simp

theorem current (x) : z.sample.F x=z.sample.p x*z.sample.f x-z.sample.u x*z.gradF x := by
  rw [Sample.F,(z.first x).deriv]
  have l := z.sample.speed x
  have p := z.sample.high
  field_simp

def density (x) :=
  ε*z.sample.ρ x*z.sample.u x^3*k₀.h (z.angle x)*w.value (z.labelY x)

def mainTerm (x) :=
  z.sample.ρ x*main (z.sample.u x) (z.sample.p x) (z.sample.f x)
    (k₀.h (z.angle x)) (k₀.d (z.angle x)) (k₀.dd (z.angle x)) (w.value (z.labelY x))

def remainder (x) :=
  z.sample.ρ x*error ε z.invM (z.sample.u x) (z.sample.p x) (z.sample.f x)
    (k₀.h (z.angle x)) (k₀.d (z.angle x)) (w.value (z.labelY x)) (w.d (z.labelY x)) (w.dd (z.labelY x))
    (z.sample.density.drift x)

def timeTerm (x) :=
  z.sample.ρ x*time ε z.invM (z.sample.u x) (z.sample.p x) (z.sample.f x) (z.gradF x)
    (z.next x) (k₀.h (z.angle x)) (k₀.d (z.angle x)) (w.value (z.labelY x)) (w.d (z.labelY x))
    (z.sample.density.drift x)

def boundary (x) :=
  ε*flux ε z.invM (z.sample.u x) (z.sample.p x) (z.sample.f x) (z.gradF x)
    (k₀.h (z.angle x)) (k₀.d (z.angle x)) (w.value (z.labelY x)) (w.d (z.labelY x))

theorem periodic_boundary : Function.Periodic (z.boundary k₀ w) P := by
  intro x
  have a : z.labelY (x+P)=z.labelY x+1 := by
    simp only [labelY,coord,z.sample.density.one]
    ring
  simp only [boundary,z.sample.pu x,z.sample.pp x,z.sample.pf x,z.periodic x,a,
    w.pv (z.labelY x),w.pd (z.labelY x),angle,z.lane.bt x,z.lane.bn x]

end Row
end Cubic
end Label
end Material
end Recovery

end

/-! ## Pointwise divergence with the moving test -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

namespace Label
variable {P ξ : ℝ}

open Frenet
variable {P ξ : ℝ}

open Oscillation.Rotor.Moments
namespace Cubic
variable {ρ p r r' φ φ' φ'' u f a m h h' h'' ε q : ℝ}

namespace Row
variable (z : Row P ε) (k₀ : Jet) (w : Test)

theorem identity (x) : HasDerivAt (z.boundary k₀ w)
    (z.timeTerm k₀ w x - (z.mainTerm k₀ w x+ε*z.remainder k₀ w x)) x := by
  let b := z.sample.ρ x/ε
  let u := z.sample.u x
  let p := z.sample.p x
  let f := z.sample.f x
  let v := z.angle x
  let y := z.labelY x
  let a := z.invM
  have ep := z.sample.high
  have i : HasDerivAt z.sample.u (b*p) x := by
    apply (z.sample.du x).congr_deriv
    unfold b p
    ring
  have j : HasDerivAt z.sample.p (b*(ε*f-u^3/2)) x := by
    apply (z.sample.dp x).congr_deriv
    simp only [bend,u,f,b]
    field_simp
  have l : HasDerivAt (fun r => k₀.h (z.angle r)) (b*(u*k₀.d v)) x := by
    rw [←mul_assoc];exact k₀.first (z.rotate x)
  have m : HasDerivAt (fun r => k₀.d (z.angle r)) (b*(u*k₀.dd v)) x := by
    rw [←mul_assoc];exact k₀.second (z.rotate x)
  have c : HasDerivAt (fun r => w.value (z.labelY r)) (b*(ε*a*(u^2/2+ε^2)*w.d y)) x := by
    rw [←mul_assoc,mul_comm _ (w.d y)];exact (w.first _).comp x (z.dy x)
  have d : HasDerivAt (fun r => w.d (z.labelY r)) (b*(ε*a*(u^2/2+ε^2)*w.dd y)) x := by
    rw [←mul_assoc,mul_comm _ (w.dd y)];exact (w.second _).comp x (z.dy x)
  have e := spatial (q:=z.sample.density.drift x) i j (z.first x) (z.second x) l m c d
    rfl rfl rfl rfl rfl rfl rfl rfl
  apply (e.const_mul ε).congr_deriv
  simp only [b,p,u,f,a,v,y,timeTerm,mainTerm,remainder]
  rw [←mul_assoc,mul_div_cancel₀ _ ep.ne']
  ring

end Row
end Cubic
end Label
end Material
end Recovery

end

/-! ## Period cancellation for the exact identity -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

namespace Label
variable {P ξ : ℝ}

open Frenet
variable {P ξ : ℝ}

open Oscillation.Rotor.Moments
namespace Cubic
variable {ρ p r r' φ φ' φ'' u f a m h h' h'' ε q : ℝ}

namespace Row
variable (z : Row P ε) (k₀ : Jet) (w : Test)

theorem drift_ct : Continuous z.sample.density.drift :=
  (z.sample.density.cdefect.sub continuous_const).div_const _

theorem continuous :
    Continuous (z.timeTerm k₀ w) ∧ Continuous (z.mainTerm k₀ w) ∧
    Continuous (z.remainder k₀ w) := by
  have hv := w.cv.comp z.coord_ct
  have hd := w.cd.comp z.coord_ct
  have hdd := w.continuous.comp z.coord_ct
  have h := k₀.ch.comp z.angle_ct
  have j := k₀.cd.comp z.angle_ct
  have m := k₀.cdd.comp z.angle_ct
  have a := z.sample.cr
  have b := z.sample.cu
  have c := z.sample.cp
  have f := z.sample.df.continuous
  have r := z.cgrad
  have d := z.cont
  have q := z.drift_ct
  unfold timeTerm time mainTerm main A₀ remainder error Rq R₁ R₂ C₀
  simp only [Function.comp_def] at hv hd hdd h j m
  exact ⟨by fun_prop,by fun_prop,by fun_prop⟩

theorem integrated :
    prim (z.timeTerm k₀ w) P=prim (z.mainTerm k₀ w) P+ε*prim (z.remainder k₀ w) P := by
  obtain ⟨l,u,v⟩ := z.continuous k₀ w
  have i : Continuous (fun x => ε*z.remainder k₀ w x) := continuous_const.mul v
  have d : Continuous (fun x => z.mainTerm k₀ w x+ε*z.remainder k₀ w x) := u.add i
  have b := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=P)
    (fun x _ => z.identity k₀ w x) ((l.sub d).intervalIntegrable _ _)
  have e := z.periodic_boundary k₀ w 0
  rw [zero_add] at e
  rw [e,sub_self,intervalIntegral.integral_sub (l.intervalIntegrable _ _) (d.intervalIntegrable _ _),
    intervalIntegral.integral_add (u.intervalIntegrable _ _) (i.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul] at b
  exact sub_eq_zero.mp b

end Row
end Cubic
end Label
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Cubic.Row.rotate
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Cubic.Row.dy
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Cubic.Row.current
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Cubic.Row.periodic_boundary
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Cubic.Row.identity
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Cubic.Row.integrated
