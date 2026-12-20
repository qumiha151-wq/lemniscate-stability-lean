import SolitonClassification.Cycles.BodyVelocities

/-! # Averaged motion with variable stress scale and an arbitrary initial phase -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Cycles
open Reflection SlowStress Mirror

def ellipsePoint (σ t R s : ℝ) : Body :=
  ((abscissa t s,σ*ordinate t s),R*width t s)

def start (σ t R : ℝ) : Body := ((0,σ*(-D*t)),R)

theorem point_zero (σ R : ℝ) {t : ℝ} (i : 0<t) :
    ellipsePoint σ t R 0=start σ t R := by
  have u := orbit_zero i
  have x : abscissa t 0=0 := congrArg (fun v => v.1.1) u
  have y : ordinate t 0= -D*t := congrArg (fun v => v.1.2) u
  have w : width t 0=1 := congrArg (fun v => v.2.1.1) u
  rw [ellipsePoint,x,y,w,mul_one,start]

theorem point_d {σ t : ℝ} (h : Sign σ) (i : 0<t) (R s : ℝ) :
    HasDerivAt (ellipsePoint σ t R)
      (vector (1/width t s) (ellipsePoint σ t R s)) s := by
  have v := signed_d h i s
  have u : HasDerivAt (fun x => (abscissa t x,σ*ordinate t x))
      (vector (1/width t s) (ellipsePoint σ t R s)).1 s := v.fst
  have w : HasDerivAt (width t) (1/width t s*(-width t s*(2*abscissa t s/3))) s :=
    v.snd.fst.fst
  apply (u.prodMk (w.const_mul R)).congr_deriv
  simp only [vector,ellipsePoint]
  exact Prod.ext rfl (by dsimp;ring)

theorem point_step (σ R : ℝ) {t : ℝ} (i : 0<t) (s : ℝ) :
    ellipsePoint σ t R (s+2*quarterMass t)=ellipsePoint σ t R s := by
  have v := orbit_step i s
  exact congrArg (fun z : State => ((z.1.1,σ*z.1.2),R*z.2.1.1)) v

theorem point_return (σ R : ℝ) {t : ℝ} (i : 0<t) (k : ℕ) (s : ℝ) :
    ellipsePoint σ t R (s+elapsedAt (2*k) t)=ellipsePoint σ t R s := by
  induction k with
  | zero => simp [elapsedAt]
  | succ k e =>
    rw [Nat.mul_succ,step_time,←add_assoc,point_step _ _ i,e]

end Cycles

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.point_d
#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.point_return
