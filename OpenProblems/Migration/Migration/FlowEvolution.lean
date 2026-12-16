import Migration.FlowMass

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff RealInnerProductSpace
open MigrationGeometry.Wave
namespace MigrationGeometry.Chart
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

namespace Graph
variable {c : Clock} {l : Label} (p : Graph c l) (t q : ℝ)

namespace Jet
variable {p t} (w : Jet p t)

def rate (q : ℝ) := l.β t q*p.L t q + p.B t q * Real.sin q * (w.j2 q - 3*p.j t q) +
    (6*p.B t q*p.gradient t q*p.L t q + 4*(p.B t q)^2*p.z t q*w.force q)/p.M t q

theorem reduce (q : ℝ) : w.exchange q = w.rate q := by
  have n := (p.speed t q).ne'
  rw [exchange,rate,w.L,w.beta,betaRate,slopeRate]
  field_simp
  unfold gradient K M
  ring

theorem spatial (q : ℝ) :
    HasDerivAt (fun r => p.B r q) (w.rate q) t := by
  rw [← w.reduce]
  exact w.dBtime q

theorem dynamics (q : ℝ) :
    HasDerivAt (fun r => p.y r q)
      (-c.α t * (p.y t q + p.J t q) + p.j t q * p.K t q) t ∧
    HasDerivAt (fun r => p.z r q)
      (-p.B t q * (p.z t q+w.J1 q) + w.j1 q * p.K t q) t ∧
    HasDerivAt (fun r => p.B r q)
      (l.β t q*p.L t q + p.B t q * Real.sin q * (w.j2 q - 3*p.j t q) +
      (6*p.B t q*p.gradient t q*p.L t q +
         4*(p.B t q)^2*p.z t q*(p.z t q+w.J1 q))/p.M t q) t := by
  rw [← (p.exact t q (w.law q)).2.2]
  exact ⟨p.dt t q,w.dz_time q,w.spatial q⟩

theorem turns (q : ℝ) (s : Real.sin q = 0) :
    p.B t q = c.α t ∧ p.z t q ≠ 0 ∧
    l.β t q = 3/2 * p.L t q ∧
    HasDerivAt (fun r => p.B r q)
      (3/2*(p.L t q)^2 + (6*c.α t*p.L t q*p.J t q +
       4*(c.α t)^2*(p.z t q + w.J1 q))/p.z t q) t := by
  obtain ⟨a,v⟩ := p.turn t q (w.law q) s
  have b : l.β t q = 3/2 * p.L t q := by rw [w.beta,w.L,s]; ring
  refine ⟨a,v,b,?_⟩
  convert w.spatial q using 1
  rw [rate,force,gradient,M,a,b,s]
  simp only [mul_zero,zero_mul,zero_add,add_zero,zero_pow (by norm_num : 2 ≠ 0)]
  field_simp

end Jet

end Graph

end MigrationGeometry.Chart
#print axioms MigrationGeometry.Chart.Graph.Jet.reduce
#print axioms MigrationGeometry.Chart.Graph.Jet.dynamics
#print axioms MigrationGeometry.Chart.Graph.Jet.turns
