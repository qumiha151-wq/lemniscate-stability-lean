import SolitonClassification.Ray.EnergyErrors

/-! # Two exponential inequalities and a monotone quantity controlling the full state -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

namespace Jet

def P (z : Jet) := z.A - z.Z/10000
def J (z : Jet) := z.Z - z.A/10000
def I (z : Jet) := z.A - z.Z - z.d^2

theorem account (z : Jet) : z.I + z.W = 2*z.A := by
  unfold I W E
  ring

theorem PE (z : Jet) : z.P ≤ z.E := by
  unfold P E
  linarith only [z.Z0]

theorem JE (z : Jet) : z.J ≤ z.E := by
  unfold J E
  linarith only [z.A0]

theorem pair (z : Jet) : z.E ≤ 2*(z.P+z.J) := by
  unfold P J E
  linarith only [z.A0,z.Z0]

namespace Local

variable {z : Jet} {δ : ℝ} (l : Local z δ)
include l

theorem I_rate : z.E/2 ≤ z.growth δ - z.decay δ - z.drift δ := by
  linarith only [l.grow,l.damp,l.drag,z.A0,z.Z0,show z.E = z.A+z.Z from rfl]

theorem P_rate : 2*z.P/3 ≤ z.growth δ - z.decay δ/10000 := by
  unfold P
  linarith only [l.grow,l.damp,z.A0,z.Z0,show z.E = z.A+z.Z from rfl]

theorem J_rate : z.decay δ - z.growth δ/10000 ≤ -(2*z.J/3) := by
  unfold J
  linarith only [l.grow,l.damp,z.A0,z.Z0,show z.E = z.A+z.Z from rfl]

theorem outward (p : 0 < z.A) (e : z.W ≤ 3*z.A) : 0 < z.growth δ := by
  linarith only [p,e,z.EW,l.grow]

end Local
end Jet

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Jet.Local.P_rate
#print axioms ClosedSimilarity.Limits.Ray.Jet.Local.J_rate
#print axioms ClosedSimilarity.Limits.Ray.Jet.Local.I_rate
