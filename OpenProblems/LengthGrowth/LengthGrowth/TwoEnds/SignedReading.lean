import LengthGrowth.TwoEnds.GridRead

/-! # The oriented curvature, arclength slope and anchored primitive in a common variable -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 420000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows
open Join Quarter Cut Closing
open Real
open LengthGrowth.Inflections
namespace Motion

variable {a : Profile} {R m l w A B C η s t : ℝ} {n : ℤ}
variable {u v : ℝ → ℝ} {d : LowJet}

variable {L : ℝ → ℝ}

variable {x y : Sources}

open Grid
namespace Wing
variable (P : Wing l a.w η C)

theorem trace (x : Sources) (j : Shape.Allowed (lengthAt l a.w t) (P.move x t)) :
    P.unitValue x t 0 = P.curvature x t 0 ∧ P.unitSlope x t 0 = P.slope x t 0 ∧
      P.unitFlux x t 0 = 0 := by
  simp only [unitValue,unitSlope,unitFlux,Weak.flat,mul_zero,P.formula x j 0,
    intervalIntegral.integral_same]
  exact ⟨trivial,trivial,by ring⟩

end Wing
namespace System
variable (D : System a n R l m η C B)

def V (x : Sources) := D.glue x (D.right.P.unitValue x) (-D.left.P.unitValue x)
def P (x : Sources) := D.glue x (D.right.P.unitSlope x) (D.left.P.unitSlope x)
def G (x : Sources) := D.glue x (D.right.P.unitFlux x) (-D.left.P.unitFlux x)
def drift (x : Sources) (t z : ℝ) :=
  D.G x t z - ((D.frame x).left t - z * (D.frame x).total t)

theorem Evolution.center (e : D.Evolution x) (ht : 0 ≤ t) :
    D.right.P.unitValue x t 0 = -D.left.P.unitValue x t 0 ∧
    D.right.P.unitSlope x t 0 = D.left.P.unitSlope x t 0 ∧
    D.right.P.unitFlux x t 0 = -D.left.P.unitFlux x t 0 := by
  have p := D.right.P.trace x (t := t) ⟨D.right.length _,D.right.move e.coupled.fixed.1 _⟩
  have q := D.left.P.trace x (t := t) ⟨D.left.length _,D.left.move e.coupled.fixed.1 _⟩
  rw [p.1,q.1,p.2.1,q.2.1,p.2.2,q.2.2,neg_zero]
  exact ⟨(D.meet x ht).1,(D.meet x ht).2,rfl⟩

theorem Evolution.readV (e : D.Evolution x) (ht : 0 ≤ t) :
    D.Reads x t (D.V x t) (D.right.P.unitValue x t) (-D.left.P.unitValue x t) :=
  e.read D ht (e.center D ht).1

theorem Evolution.readP (e : D.Evolution x) (ht : 0 ≤ t) :
    D.Reads x t (D.P x t) (D.right.P.unitSlope x t) (D.left.P.unitSlope x t) :=
  e.read D ht (e.center D ht).2.1

theorem Evolution.readG (e : D.Evolution x) (ht : 0 ≤ t) :
    D.Reads x t (D.G x t) (D.right.P.unitFlux x t) (-D.left.P.unitFlux x t) :=
  e.read D ht (e.center D ht).2.2

theorem Evolution.contV (e : D.Evolution x) : Continuous (Function.uncurry (D.V x)) :=
  e.glue_cont D (D.right.value_cont e.coupled.fixed.1) (D.left.value_cont e.coupled.fixed.1).neg
    (fun _ ht => (e.center D ht).1)

theorem Evolution.contP (e : D.Evolution x) : Continuous (Function.uncurry (D.P x)) :=
  e.glue_cont D (Weak.flat_cont (D.right.slope_cont e.coupled.fixed.1) _ _)
    (Weak.flat_cont (D.left.slope_cont e.coupled.fixed.1) _ _) (fun _ ht => (e.center D ht).2.1)

theorem Evolution.contG (e : D.Evolution x) : Continuous (Function.uncurry (D.G x)) :=
  e.glue_cont D (Weak.flat_cont (D.right.flux_cont e.coupled.fixed.1) _ _)
    (Weak.flat_cont (D.left.flux_cont e.coupled.fixed.1) _ _).neg
    (fun _ ht => (e.center D ht).2.2)

theorem Evolution.contB (e : D.Evolution x) : Continuous (Function.uncurry (D.drift x)) :=
  (e.contG D).sub ((((e.good D).shift.r).comp continuous_fst).sub
    (continuous_snd.mul (((e.good D).size.r).comp continuous_fst)))

end System
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.System.Evolution.contV
#print axioms LengthGrowth.TwoEnds.Motion.System.Evolution.contB
