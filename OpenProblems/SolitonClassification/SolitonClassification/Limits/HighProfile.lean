import SolitonClassification.Limits.SlowMotion

/-! # Closed high-stress curves in the two standard normalizations -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Radius

/-- A closed immersion, with its origin at the similarity center and
a marked stress maximum. Both unit dilation and unit generator are allowed. -/
structure Profile where
  c : ClosedUnitFrenetCurve
  a : ℝ
  b : ℝ
  o : ℝ
  law : ∀ s, c.positionForce s= -a*c.normalSupport s-b*c.tangentSupport s
  normalized : a^2+b^2=1 ∨ a=1
  varies : ¬∃ k, ∀ s, c.k s=k
  peak : ∀ s, stress c s ≤ stress c o

namespace Profile
variable (p : Profile)

def H := stress p.c p.o
def A := √p.H
def D := (p.a:ℂ)+(p.b:ℂ)*Complex.I
def arcAt (t : ℝ) := p.o+p.A*t

theorem law' (s : ℝ) : p.c.positionForce s= -p.a*p.c.normalSupport s-p.b*p.c.tangentSupport s+
    0*p.c.ty s-0*p.c.tx s := by rw [p.law];ring

theorem ap : 0<p.a := (Pitch.universal_pitch _ _ _ _ _ p.law').1

theorem pitch : |p.b| ≤ 10^128*p.a := by
  rcases (Pitch.universal_pitch _ _ _ _ _ p.law').2 with ⟨k,_,_,_,_,_,g,_⟩|j
  · exact (p.varies ⟨k,g⟩).elim
  exact j.1

theorem a_le : p.a≤1 := by
  rcases p.normalized with h|h
  · nlinarith [sq_nonneg p.b]
  exact h.le

theorem lower_a : 1≤p.a+|p.b| := by
  rcases p.normalized with h|h
  · nlinarith [p.ap,abs_nonneg p.b,sq_abs p.b]
  linarith [abs_nonneg p.b]

theorem Hp : 0<p.H := by
  by_contra! q
  apply p.varies
  refine ⟨0,fun t => ?_⟩
  have r : stress p.c t ≤ 0 := (p.peak t).trans q
  have u : (p.c.k t^2/2)^2+p.c.v t^2≤0 := Real.sqrt_eq_zero'.mp
    (le_antisymm r (Real.sqrt_nonneg _))
  have j : p.c.k t^2/2=0 := by nlinarith [sq_nonneg (p.c.v t)]
  nlinarith

theorem Ap : 0<p.A := Real.sqrt_pos.mpr p.Hp
theorem A_sq : p.A^2=p.H := Real.sq_sqrt p.Hp.le

theorem arcAt_d (t : ℝ) : HasDerivAt p.arcAt p.A t := by
  apply ((hasDerivAt_const_mul p.A).const_add p.o)

end Profile

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Profile.pitch
#print axioms ClosedSimilarity.Limits.Profile.Hp
