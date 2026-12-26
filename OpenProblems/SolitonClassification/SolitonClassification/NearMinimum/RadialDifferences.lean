import SolitonClassification.NearMinimum.ExponentialControl

/-! # The four exact normalized difference equations at a common fraction -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace NearMinimum

section
open Spiral Excess
namespace Passage
namespace Compare

variable {f g z : Leg} {a b c d l r s t x y u v e L H q B C K κ σ τ ε : ℝ}

/-- A finite difference, in units of an arbitrary positive distance.
The second leg is evaluated at the same fraction of its own time. -/
def gap (f g : Leg) (l d : ℝ) : Leg where
  k t := (g.k (l*t)-f.k t)/d
  v t := (g.v (l*t)-f.v t)/d
  F t := (g.F (l*t)-f.F t)/d
  G t := (g.G (l*t)-f.G t)/d

def cubic (x y : ℝ) := (x^2+x*y+y^2)/2
def speed (l d : ℝ) := (l-1)/d
def diff (l d t : ℝ) := speed l d*ν t*ν (l*t)

theorem clock_diff (i : 0≤l) (j : 0≤t) :
    l*ν (l*t)-ν t=(l-1)*ν t*ν (l*t) := by
  have x := base_pos j
  have y := base_pos (mul_nonneg i j)
  unfold ν
  field_simp
  unfold base
  ring

theorem scaled_diff (i : 0≤l) (j : 0≤t) (d : ℝ) :
    (l*ν (l*t)-ν t)/d=diff l d t := by
  rw [clock_diff i j,diff,speed]
  ring

theorem cubic_eq (a b : ℝ) : b^3/2-a^3/2=cubic a b*(b-a) := by unfold cubic;ring

theorem cubic_nn (a b : ℝ) : 0≤cubic a b := by
  unfold cubic
  nlinarith only [sq_nonneg a,sq_nonneg b,sq_nonneg (a+b)]

theorem cubic_le (i : |a|≤q) (j : |b|≤q) : cubic a b≤2*q^2 := by
  have x := pow_le_pow_left₀ (abs_nonneg _) i 2
  have y := pow_le_pow_left₀ (abs_nonneg _) j 2
  rw [sq_abs] at x y
  unfold cubic
  nlinarith only [x,y,sq_nonneg (a-b),sq_nonneg q]

theorem sum (f g : Leg) (l d t : ℝ) :
    (gap f g l d).total t=(g.total (l*t)-f.total t)/d := by
  unfold Leg.total; simp only [gap]; ring

theorem terminal (i : 0<r)
    (m : f.total r=σ*q) (n : g.total s=σ*q) (d : ℝ) :
    (gap f g (s/r) d).total r=0 := by
  rw [sum,div_mul_cancel₀ _ i.ne',m,n,sub_self,zero_div]

end Compare
end Passage

end

/-! ## The four exact difference equations, including the moving endpoints -/

section
open Spiral Excess
namespace Passage
namespace Compare

variable {f g z : Leg} {a b c d l r s t x y u v e L H q B C K κ σ τ ε : ℝ}

structure Equations (f g : Leg) (l d a b A B : ℝ) : Prop where
  first : Flow f a b
  second : Flow g A B
  pos : 0<l

variable {A : ℝ}
namespace Equations
variable (h : Equations f g l d a b A B)
include h

theorem dk (i : 0≤t) :
    HasDerivAt (gap f g l d).k
      ((gap f g l d).v t-ν t*(gap f g l d).k t/3+
        speed l d*g.v (l*t)-diff l d t*g.k (l*t)/3) t := by
  have k := (h.second.dk _ (mul_nonneg h.pos.le i)).comp t (hasDerivAt_const_mul l)
  apply ((k.sub (h.first.dk _ i)).div_const d).congr_deriv
  rw [←scaled_diff h.pos.le i]
  simp only [gap,speed]
  ring

theorem dv (i : 0≤t) :
    HasDerivAt (gap f g l d).v
      ((gap f g l d).F t-cubic (f.k t) (g.k (l*t))*(gap f g l d).k t-
        2*ν t*(gap f g l d).v t/3+speed l d*(g.F (l*t)-g.k (l*t)^3/2)-
        2*diff l d t*g.v (l*t)/3) t := by
  have k := (h.second.dv _ (mul_nonneg h.pos.le i)).comp t (hasDerivAt_const_mul l)
  apply ((k.sub (h.first.dv _ i)).div_const d).congr_deriv
  rw [←scaled_diff h.pos.le i]
  simp only [gap,speed,cubic]
  ring

theorem dF (i : 0≤t) :
    HasDerivAt (gap f g l d).F
      (f.G t*(gap f g l d).k t+(gap f g l d).G t*g.k (l*t)-
        ν t*((gap f g l d).F t+(B-b)/d)+speed l d*g.G (l*t)*g.k (l*t)-
        diff l d t*(g.F (l*t)+B)) t := by
  have k := (h.second.dF _ (mul_nonneg h.pos.le i)).comp t (hasDerivAt_const_mul l)
  apply ((k.sub (h.first.dF _ i)).div_const d).congr_deriv
  rw [←scaled_diff h.pos.le i]
  simp only [gap,speed]
  ring

theorem dG (i : 0≤t) :
    HasDerivAt (gap f g l d).G
      (ν t*((A-a)/d-(gap f g l d).G t)-f.F t*(gap f g l d).k t-
        g.k (l*t)*(gap f g l d).F t-speed l d*g.k (l*t)*g.F (l*t)+
        diff l d t*(A-g.G (l*t))) t := by
  have k := (h.second.dG _ (mul_nonneg h.pos.le i)).comp t (hasDerivAt_const_mul l)
  apply ((k.sub (h.first.dG _ i)).div_const d).congr_deriv
  rw [←scaled_diff h.pos.le i]
  simp only [gap,speed]
  ring

end Equations
end Compare
end Passage

end

end NearMinimum

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.Compare.terminal
#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.Compare.scaled_diff
#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.Compare.Equations.dk
#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.Compare.Equations.dv
#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.Compare.Equations.dF
#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.Compare.Equations.dG
