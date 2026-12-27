import LengthGrowth.LongChords.SharpDissipation

/-! # Force tests in the bending coordinate -/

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

namespace Equation
open Label Label.Geometry Label.ForceTest Frenet Average Oscillation.Rotor
variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M} {u₁ : Batch ps c C}
  {P : ℝ} {Y₁ Y₂ : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ} {φ ψ : ℝ → ℝ}
  {A₁ : Mark → ℝ} {B : ℝ}

def stamped (u₁ : Batch ps c C) (n : ℕ) (s y : ℝ) :=
  let t := (ps n).phys s
  mark (ps n) t ((path (u₁.smooth n)).index t y)

theorem stamped_ct (u₁ : Batch ps c C) (n s) : Continuous (stamped u₁ n s) :=
  by
    let t := (ps n).phys s
    let d := path (u₁.smooth n)
    have v : Continuous (d.index t) := (d.atTime t).cp (d.offset t)
    have a : Continuous (mark (ps n) t) :=
      (dataAt (ps n) t).cu.prodMk ((dataAt (ps n) t).cp.prodMk
        (tangent_smooth (curveAt (ps n) t).smooth (curveAt (ps n) t).regular).continuous)
    exact a.comp v

def weighted (w : Axis c K ε m) (f : ℝ → ℝ) (x) := w.g x*w.f x*f x

theorem weighted_ct (w : Axis c K ε m) (a : Continuous f) :
    Continuous (weighted w f) := (w.cg.mul w.df.continuous).mul a

theorem read_test (u₁ : Batch ps c C) (J : Projection) (i : Continuous A₁)
    (h : Continuous φ) (l : Periodic φ) (n s k) :
    test u₁ A₁ φ n s = (ps n).alpha s*pair φ
      (weighted (frameAt u₁ J n s k) (A₁ ∘ stamped u₁ n s)) := by
  let p := ps n
  let a := u₁.smooth n
  let t := p.phys s
  let w := dataAt p t
  let d := path a
  let F (x) := w.ρ x*w.f x*(A₁ (mark p t x)*φ (d.forward t x))
  have j : Continuous F :=
    (w.cr.mul w.df.continuous).mul ((i.comp ((mark_ct a).comp
      (continuous_const.prodMk continuous_id))).mul
        (h.comp (((d.atTime t).cc).add continuous_const)))
  have r : Function.Periodic F p.shape.period := by
    intro x
    have e : mark p t (x+p.shape.period)=mark p t x := by
      exact Prod.ext (w.pu x) (Prod.ext (w.pp x)
        (tangent_periodic (curveAt p t).smooth (curveAt p t).periodic x))
    have g : d.forward t (x+p.shape.period)=d.forward t x+1 := by
      change (d.atTime t).code (x+(ps n).shape.period)+_=_
      rw [(d.atTime t).one,Path.forward,add_right_comm]
    unfold F
    rw [w.pr,w.pf,e,g,l]
  change p.alpha s*prim F p.shape.period=_
  rw [←w.density.pull_total (d.offset t) j r]
  congr 1
  apply intervalIntegral.integral_congr
  intro x _
  change F (d.index t x)*w.density.jac (d.offset t) x =
    φ x*(w.ρ (d.index t x)*w.density.jac (d.offset t) x*w.f (d.index t x)*
      A₁ (mark p t (d.index t x)))
  unfold F
  rw [d.right]
  ring
end Equation
end Material
end Recovery

end

/-! ## The four coefficients in the finite velocity equation -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

namespace Equation
open Label Label.Geometry Label.ForceTest Frenet Average Oscillation.Rotor
variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M} {u₁ : Batch ps c C}
  {P : ℝ} {Y₁ Y₂ : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ} {φ ψ : ℝ → ℝ}
  {A₁ : Mark → ℝ} {B : ℝ}

def normalMark (J : Projection) (z : Mark) := J.L (side z)
def torque (J : Projection) (z : Mark) := ‖forceVector z‖*normalMark J z
def tilt (J : Projection) (z : Mark) := z.1*J.L (ForceTest.axis z)
def moment (J : Projection) (z : Mark) := tilt J z*(z.1^2/2)

theorem normal_ct (J : Projection) : Continuous (normalMark J) :=
  J.L.continuous.comp (continuous_const.mul continuous_snd.snd)
theorem torque_ct (J : Projection) : Continuous (torque J) := force_ct.norm.mul (normal_ct J)
theorem tilt_ct (J : Projection) : Continuous (tilt J) :=
  continuous_fst.mul (J.L.continuous.comp continuous_snd.snd)
theorem moment_ct (J : Projection) : Continuous (moment J) :=
  (tilt_ct J).mul ((continuous_fst.pow 2).div_const _)

theorem size_mark (u₁ : Batch ps c C) (J : Projection) (n s k y) :
    ‖forceVector (stamped u₁ n s y)‖=(frameAt u₁ J n s k).root y^2 := by
  let p := ps n
  let t := p.phys s
  let x := (path (u₁.smooth n)).index t y
  have i : 0<k₁ n := p.zoom
  rw [stamped,physical,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    one_div,inv_mul_eq_div,Axis.root,Real.sq_sqrt (Real.sqrt_nonneg _)]
  exact (Geometry.radius (curveAt p t) p.zoom x).symm

theorem defect_mark (u₁ : Batch ps c C) (J : Projection) (n s k y) :
    let w := frameAt u₁ J n s k
    defect J (stamped u₁ n s y)=
      3*w.energy y*w.N y+2*w.p y*w.T y-3*mean*(w.root y^2*w.N y) := by
  intro w
  simp only [defect,transfer,map_sub,map_add,map_smul,smul_eq_mul,size_mark u₁ J n s k]
  change 3*w.energy y*w.N y+2*w.p y*w.T y-3*mean*w.root y^2*w.N y=_
  ring

theorem torque_mark (u₁ : Batch ps c C) (J : Projection) (n s k y) :
    torque J (stamped u₁ n s y)=(frameAt u₁ J n s k).root y^2*(frameAt u₁ J n s k).N y := by
  rw [torque,size_mark u₁ J n s k]
  rfl
end Equation
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.stamped_ct
#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.weighted_ct
#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.read_test
#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.normal_ct
#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.torque_ct
#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.tilt_ct
#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.moment_ct
#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.size_mark
#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.defect_mark
#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.torque_mark
