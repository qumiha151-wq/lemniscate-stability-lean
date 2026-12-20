import SolitonClassification.Limits.OrbitFrame

/-! # Differentiation in the signed slow clock -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Exponential
open Branch

namespace Orbit
variable {p : Circuit} (g : p.slow.Chart)

def speed (p : Circuit) (o : Bool) (t : ℝ) := sign o/s p t

def D (p : Circuit) (o : Bool) (t : ℝ) (f : ℝ → ℝ) (v : ℝ) :=
  HasDerivAt f (speed p o t*v) t

namespace D
variable {o : Bool} {t x y : ℝ} {f h : ℝ → ℝ}

theorem deriv (a : D p o t f x) : HasDerivAt f (speed p o t*x) t := a

theorem change (a : D p o t f x) (e : x=y) : D p o t f y := e ▸ a

theorem mul (a : D p o t f x) (b : D p o t h y) :
    D p o t (fun u => f u*h u) (x*h t + f t*y) := by
  apply (a.deriv.mul b.deriv).congr_deriv;ring

theorem power (a : D p o t f x) (n : ℕ) :
    D p o t (fun u => f u^n) (n*f t^(n-1)*x) := by
  apply (a.deriv.pow n).congr_deriv;ring

theorem add (a : D p o t f x) (b : D p o t h y) :
    D p o t (fun u => f u+h u) (x+y) := by
  apply (a.deriv.add b.deriv).congr_deriv;ring

theorem const (p : Circuit) (o : Bool) (t c : ℝ) : D p o t (fun _ => c) 0 := by
  unfold D;rw [mul_zero];exact hasDerivAt_const _ _

theorem chain (a : D p o t f x) (b : HasDerivAt h y (f t)) :
    D p o t (fun u => h (f u)) (x*y) := by
  apply (b.comp t a.deriv).congr_deriv;ring

end D

theorem read_Z (o : Bool) (t : ℝ) : read g o t (frame g).Z= -p.slow.F t/s p t := by
  rw [Frame.Z,map_add,map_mul,map_mul,read_x,read_y,read_V,read_U,X,Y,
    p.normal_load (g.live t)]
  have i := s_pos g t
  field_simp
  linear_combination p.along t*p.slow.v t*sign_mul o

end Orbit

end Exponential

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Exponential.Orbit.D.power
#print axioms ClosedSimilarity.Limits.Exponential.Orbit.read_Z
