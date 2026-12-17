import LengthGrowth.Barrier.Comparison
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! Returning to physical arclength and the reflection data. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Barrier
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

section

open Real
abbrev FiveVec := Fin 5 → ℝ
def attach (x : FourVec) (c : ℝ) : FiveVec := ![x 0,x 1,x 2,x 3,c]
def project (x : FiveVec) : FourVec := fun i => x i.castSucc
def sample (y : Lines) (t : ℝ) := attach (values y t) (freq y)
def trial (y v w : Lines) (p : Param) (t : ℝ) :=
  sample y t + p 0 • sample v t + p 1 • sample w t

theorem project_trial (y v w : Lines) (p : Param) (t : ℝ) :
    project (trial y v w p t) = predicted y v w p t := by
  apply eq_four <;>
    simp [project,trial,predicted,sample,attach,columns] <;> ring!

theorem trial_constant (y v w : Lines) (p : Param) (t : ℝ) :
    trial y v w p t 4 = frequency y v w p := rfl

def fromArc (u : ℝ → FiveVec) (t : ℝ) := project (u (clock t))

theorem orbit_of_arc {y v w : Lines} {p : Param} {u : ℝ → FiveVec}
    (hi : u 0 = trial y v w p 0)
    (hd : ∀ s, HasDerivAt u (attach (vectorField (project (u s)) (u s 4)) 0) s)
    (hw : ∀ s, u s 4 = frequency y v w p) : Orbit y v w p (fromArc u) := by
  constructor
  · rw [fromArc,clock_zero,hi,project_trial]
  intro t
  have e := hd (clock t)
  rw [hw] at e
  have d := e.scomp t (clock_deriv t)
  apply hasDerivAt_pi.mpr
  intro i
  have a := hasDerivAt_pi.mp d i.castSucc
  fin_cases i <;> exact a

end

section

def origin (a b : ℝ) : FiveVec := ![0,a,0,0,b]

theorem sample_start (y : Lines) {m n : ℤ} (k : first y.k = 0)
    (p : first y.p = m) (f : first y.f = 0) (g : first y.g = 0) (j : y.w = n) :
    sample y 0 = origin (m/grid) (n/grid) := by
  funext i
  fin_cases i <;> simp [sample,attach,values,freq,draw_first,k,p,f,g,j,origin]

theorem sample_stop (y : Lines) {a b c d e : ℤ} (k : last y.k = a)
    (p : last y.p = b) (f : last y.f = c) (g : last y.g = d) (j : y.w = e) :
    sample y Real.pi =
      (![a/grid,b/grid,c/grid,d/grid,e/grid] : FiveVec) := by
  funext i
  fin_cases i <;> simp [sample,attach,values,freq,draw_last,k,p,f,g,j]

def slopeShift (p : Param) : ℝ := (-33079 / 2^40)*p 0 + (-1691909 / 2^40)*p 1
def spinShift (p : Param) : ℝ := (-1473659 / 2^40)*p 0 + (-181365 / 2^40)*p 1

theorem shift_bounds {p : Param} (h : ‖p‖ ≤ shot) :
    |slopeShift p| < 1/10^13 ∧ |spinShift p| < 1/10^13 := by
  obtain ⟨a,b⟩ := abs_le.mp ((pair_coord p 0).trans h)
  obtain ⟨c,d⟩ := abs_le.mp ((pair_coord p 1).trans h)
  unfold shot at a b c d
  rw [slopeShift,spinShift,abs_lt,abs_lt]
  constructor <;> constructor <;> linarith only [a,b,c,d]

theorem init_trial (y v w : Lines) {a b : ℝ}
    (hy : sample y 0 = origin a b)
    (hv : sample v 0 = origin (-33079 / 2^40) (-1473659 / 2^40))
    (hw : sample w 0 = origin (-1691909 / 2^40) (-181365 / 2^40)) (p : Param) :
    trial y v w p 0 = origin (a + slopeShift p) (b + spinShift p) := by
  rw [trial,hy,hv,hw]
  funext i
  fin_cases i <;> simp [origin,slopeShift,spinShift] <;> ring!

end

end LengthGrowth.Barrier
