import Migration.FlowJets

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff RealInnerProductSpace
open MigrationGeometry.Wave
namespace MigrationGeometry.Chart
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

namespace Graph
variable {c : Clock} {l : Label} (p : Graph c l) (t q : ℝ)

def gradient := Real.sin q * Real.cos q + p.z t q * p.J t q

theorem dM : HasDerivAt (p.M t) (2*p.gradient t q) q := by
  convert ((Real.hasDerivAt_sin q).pow 2).add ((p.dz t q).pow 2) using 1 <;> try rfl
  unfold gradient
  norm_num
  ring

theorem dm :
    HasDerivAt (l.m t) (p.k t q*p.M t q + p.d t q*(2*p.gradient t q)) q := by
  exact ((p.dd t q).mul (p.dM t q)).congr_of_eventuallyEq
    (Eventually.of_forall (fun z => p.mass t z))

theorem ratio : p.d t q = l.m t q / p.M t q :=
  (eq_div_iff (p.speed t q).ne').mpr (p.mass t q).symm

namespace Jet
variable {p t} (w : Jet p t)

theorem dMtime (q : ℝ) :
    HasDerivAt (fun r => p.M r q) (2*p.z t q * w.slopeRate q) t := by
  convert ((w.dz_time q).pow 2).const_add (Real.sin q^2) using 1 <;> try rfl
  norm_num

theorem transported (q : ℝ) :
    l.dm t q = (p.k t q * p.M t q + p.d t q * (2*p.gradient t q))*l.β t q +
      p.d t q * p.M t q * w.betaRate q := by
  have h := (l.tx t q).unique ((p.dm t q).mul (w.dBeta q))
  rw [show p.d t q*p.M t q = l.m t q from (p.mass t q).symm]
  exact h

def exchange (q : ℝ) := p.L t q*l.β t q + p.B t q*(2*w.betaRate q) +
  4*p.B t q*(p.gradient t q*l.β t q-p.z t q*w.slopeRate q)/p.M t q

theorem dBtime (q : ℝ) : HasDerivAt (fun r => p.B r q) (w.exchange q) t := by
  have g := (p.speed t q).ne'
  have h := (l.xt t q).div (w.dMtime q) g
  have d : HasDerivAt (fun r => p.d r q) _ t :=
    h.congr_of_eventuallyEq (Eventually.of_forall (fun u => p.ratio u q))
  convert d.pow 2 using 1 <;> try rfl
  rw [exchange,B,Graph.L,w.transported,show l.m t q = p.d t q * p.M t q from p.mass t q]
  norm_num
  field_simp
  ring

end Jet

end Graph

end MigrationGeometry.Chart
#print axioms MigrationGeometry.Chart.Graph.Jet.transported
#print axioms MigrationGeometry.Chart.Graph.Jet.dBtime
