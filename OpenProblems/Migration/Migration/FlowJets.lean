import Migration.FlowRegular

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff RealInnerProductSpace
open MigrationGeometry.Wave
namespace MigrationGeometry.Chart
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

namespace Graph
variable {c : Clock} {l : Label} (p : Graph c l) (t q : ℝ)

/-- Only extra spatial derivatives and interchange of the two mixed derivatives
    at this time slice are required. -/
structure Jet {c : Clock} {l : Label} (p : Graph c l) (t : ℝ) where
  law : ∀ q, p.Law t q
  j1 : ℝ → ℝ
  j2 : ℝ → ℝ
  J1 : ℝ → ℝ
  first : ∀ x, HasDerivAt (p.j t) (j1 x) x
  second : ∀ x, HasDerivAt j1 (j2 x) x
  third : ∀ x, HasDerivAt (p.J t) (J1 x) x
  mixed : ∀ x, HasDerivAt (fun r => p.z r x) (deriv (p.V t) x) t

namespace Jet
variable {p t} (w : Jet p t)

theorem L (q : ℝ) :
    p.L t q = Real.cos q * p.j t q + Real.sin q * w.j1 q := by
  have d := (((Real.hasDerivAt_sin q).mul (w.first q)).const_add (c.α t))
  apply (p.db t q).unique
  exact d.congr_of_eventuallyEq (Eventually.of_forall fun x => (p.exact t x (w.law x)).1)

theorem beta (q : ℝ) :
    l.β t q = 3/2 * Real.cos q * p.j t q + 1/2 * Real.sin q * w.j1 q := by
  rw [(p.exact t q (w.law q)).2.1,w.L]
  ring

def betaRate (x : ℝ) := (-3*Real.sin x*p.j t x + 4*Real.cos x*w.j1 x + Real.sin x*w.j2 x)/2

theorem dBeta (q : ℝ) : HasDerivAt (l.β t) (w.betaRate q) q := by
  have d := ((((Real.hasDerivAt_cos q).const_mul (3/2)).mul (w.first q))).add
    (((Real.hasDerivAt_sin q).const_mul (1/2)).mul (w.second q))
  rw [show l.β t = _ from funext w.beta]
  convert d using 1 <;> try rfl
  unfold betaRate
  ring

def force (x : ℝ) := p.z t x + w.J1 x

theorem dK (q : ℝ) : HasDerivAt (p.K t) (-Real.sin q * w.force q) q := by
  convert ((Real.hasDerivAt_cos q).mul (p.dz t q)).sub
    ((Real.hasDerivAt_sin q).mul (w.third q)) using 1 <;> try rfl
  unfold force
  ring

def slopeRate (q : ℝ) := -p.B t q*w.force q + w.j1 q*p.K t q

theorem dV (q : ℝ) : HasDerivAt (p.V t) (w.slopeRate q) q := by
  rw [show p.V t = _ from funext (fun x => (p.exact t x (w.law x)).2.2)]
  convert (((p.dy t q).add (w.third q)).const_mul (-c.α t)).add
    ((w.first q).mul (w.dK q)) using 1 <;> try rfl
  rw [slopeRate,(p.exact t q (w.law q)).1,force]
  ring

theorem dz_time (q : ℝ) : HasDerivAt (fun r => p.z r q) (w.slopeRate q) t := by
  rw [← (w.dV q).deriv]
  exact w.mixed q

end Jet

end Graph

end MigrationGeometry.Chart
#print axioms MigrationGeometry.Chart.Graph.Jet.dBeta
#print axioms MigrationGeometry.Chart.Graph.Jet.dz_time
