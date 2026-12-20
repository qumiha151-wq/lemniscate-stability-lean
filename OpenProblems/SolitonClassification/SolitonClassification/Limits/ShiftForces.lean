import SolitonClassification.Limits.ClosedDrift

/-! # Translating the origin of arclength preserves the entire support system -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

def rebase {a b : ℝ} (z : Pitch.Orbit a b) (o : ℝ) : Pitch.Orbit a b where
  k s := z.k (o+s)
  v s := z.v (o+s)
  F s := z.F (o+s)
  G s := z.G (o+s)
  dk s := by simpa only [Function.comp_def,mul_one] using
    (z.dk (o+s)).comp s ((hasDerivAt_id' _).const_add o)
  dv s := by simpa only [Function.comp_def,mul_one] using
    (z.dv (o+s)).comp s ((hasDerivAt_id' _).const_add o)
  dF s := by simpa only [Function.comp_def,mul_one] using
    (z.dF (o+s)).comp s ((hasDerivAt_id' _).const_add o)
  dG s := by simpa only [Function.comp_def,mul_one] using
    (z.dG (o+s)).comp s ((hasDerivAt_id' _).const_add o)
  period := z.period
  pos := z.pos
  pk s := by simp only [←add_assoc,z.pk _]
  pv s := by simp only [←add_assoc,z.pv _]
  pF s := by simp only [←add_assoc,z.pF _]
  pG s := by simp only [←add_assoc,z.pG _]
  moving := by
    obtain ⟨s,h⟩ := z.moving
    exact ⟨s-o,by simpa using h⟩

namespace Profile
variable (p : Profile)

def circuit : Exponential.Circuit where
  a := p.a
  b := p.b
  z := rebase p.orbit p.o
  ap := p.ap
  normalized := p.normalized
  o := 0
  peak t := by
    change Radius.stress p.c (p.o+t) ≤ Radius.stress p.c (p.o+0)
    rw [add_zero];exact p.peak _

theorem mark : p.circuit.H=p.H := by
  change Radius.stress p.c (p.o+0)=_
  rw [add_zero];rfl

theorem scale : p.circuit.A=p.A := congrArg Real.sqrt p.mark

end Profile

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Profile.mark
#print axioms ClosedSimilarity.Limits.Profile.scale
