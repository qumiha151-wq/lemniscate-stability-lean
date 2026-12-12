import SolitonClassification.FrozenStress
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Exact cancellations in the outgoing coordinates of a frozen stress orbit. -/

noncomputable section
set_option maxHeartbeats 1600000
namespace ClosedSimilarity.FrozenStress.Orbit

variable (z : Orbit)

def h (s : ℝ) := -z.radial s
def B (s : ℝ) := z.transverse s
def f (s : ℝ) := -z.p s
def g (s : ℝ) := z.q s
def D (s : ℝ) := 2*z.f s^3-z.f s-1/3
def L (s : ℝ) := z.B s+z.k s*z.g s/(3*z.h s)+z.D s/(9*z.h s^2)
def P (s : ℝ) := z.k s*z.f s-3*z.B s^2/2
def cancelWeight (s : ℝ) := Real.exp (-z.P s/(6*z.h s^2))/Real.sqrt (z.h s)
def q0 (s : ℝ) := -z.L s*z.cancelWeight s

theorem h_hasDerivAt (s : ℝ) : HasDerivAt z.h (z.f s^2) s := by
  convert! (z.radial_hasDerivAt s).neg using 1
  simp [f]

theorem B_hasDerivAt (s : ℝ) : HasDerivAt z.B (-z.f s*z.g s) s := by
  convert! z.transverse_hasDerivAt s using 1
  simp [f,g]

theorem f_hasDerivAt (s : ℝ) : HasDerivAt z.f (z.k s*z.g s) s := by
  convert! (z.dp s).neg using 1
  simp [g]

theorem g_hasDerivAt (s : ℝ) : HasDerivAt z.g (-z.k s*z.f s) s := by
  convert! z.dq s using 1
  simp [f]

theorem D_hasDerivAt (s : ℝ) :
    HasDerivAt z.D ((6*z.f s^2-1)*(z.k s*z.g s)) s := by
  have a := z.f_hasDerivAt s
  convert! ((((a.pow 3).const_mul 2).sub a).sub_const (1/3)) using 1
  ring

/-- Differentiating the product eliminates the curvature derivative. -/
theorem kg_hasDerivAt (s : ℝ) :
    HasDerivAt (fun x => z.k x*z.g x)
      (3*z.h s*z.f s*z.g s+(3*z.f s^2-1)*z.B s) s := by
  convert! (z.dk s).mul (z.g_hasDerivAt s) using 1
  unfold h B f g radial transverse
  linear_combination 3/2*z.p s*z.k s^2 * z.unit s

theorem P_hasDerivAt (s : ℝ) : HasDerivAt z.P (z.h s*(3*z.f s^2-2)) s := by
  convert! ((z.dk s).mul (z.f_hasDerivAt s)).sub
    ((((z.B_hasDerivAt s).pow 2).const_mul 3).div_const 2) using 1
  unfold h B f g radial transverse
  linear_combination -3*z.p s*z.v s * z.unit s

theorem L_hasDerivAt (s : ℝ) (hs : 0 < z.h s) :
    HasDerivAt z.L ((z.f s^2-1/3)*z.L s/z.h s -
      (3*z.f s^2-1/3)*z.D s/(9*z.h s^3)) s := by
  have a := z.h_hasDerivAt s
  have b := (z.kg_hasDerivAt s).div (a.const_mul 3) (by positivity)
  have c := (z.D_hasDerivAt s).div ((a.pow 2).const_mul 9) (by simp only [Pi.pow_apply]; positivity)
  convert! ((z.B_hasDerivAt s).add b).add c using 1
  simp only [L, Pi.pow_apply]
  field_simp [hs.ne']
  ring

theorem cancelWeight_hasDerivAt (s : ℝ) (hs : 0 < z.h s) :
    HasDerivAt z.cancelWeight
      (z.cancelWeight s*(z.P s*z.f s^2/(3*z.h s^3) - (z.f s^2-1/3)/z.h s)) s := by
  have pos := Real.sqrt_pos.mpr hs
  have a := z.h_hasDerivAt s
  have b := (z.P_hasDerivAt s).neg.div ((a.pow 2).const_mul 6) (by simp only [Pi.pow_apply]; positivity)
  have r : HasDerivAt (fun t => Real.sqrt (z.h t))
      (Real.sqrt (z.h s)*z.f s^2/(2*z.h s)) s := by
    convert! a.sqrt hs.ne' using 1
    field_simp [pos.ne',hs.ne']
    rw [Real.sq_sqrt hs.le,mul_comm]
  convert! b.exp.div r pos.ne' using 1
  simp only [cancelWeight, Pi.pow_apply, Pi.neg_apply, Pi.div_apply]
  field_simp [pos.ne',hs.ne']
  ring

/-- The exponential factor removes the oscillatory leading term. -/
theorem q0_hasDerivAt (s : ℝ) (hs : 0 < z.h s) :
    HasDerivAt z.q0 (z.P s*z.f s^2*z.q0 s/(3*z.h s^3) +
      Real.exp (-z.P s/(6*z.h s^2))*(3*z.f s^2-1/3)*z.D s/
        (9*z.h s^3*Real.sqrt (z.h s))) s := by
  convert! (z.L_hasDerivAt s hs).neg.mul (z.cancelWeight_hasDerivAt s hs) using 1
  simp only [q0, cancelWeight, Pi.neg_apply]
  field_simp [hs.ne', (Real.sqrt_pos.mpr hs).ne']
  ring

end ClosedSimilarity.FrozenStress.Orbit
#print axioms ClosedSimilarity.FrozenStress.Orbit.L_hasDerivAt
#print axioms ClosedSimilarity.FrozenStress.Orbit.P_hasDerivAt
#print axioms ClosedSimilarity.FrozenStress.Orbit.q0_hasDerivAt
