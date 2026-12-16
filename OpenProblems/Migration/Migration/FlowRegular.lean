import Migration.FlowCoordinates

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff RealInnerProductSpace
open MigrationGeometry.Wave
namespace MigrationGeometry.Chart
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

namespace Graph
variable {c : Clock} {l : Label} (p : Graph c l) (t q : ℝ)

def j := Real.sin q * (p.B t q - c.α t) + Real.cos q * p.C t q
def K := Real.cos q * p.z t q - Real.sin q * p.J t q

def System (u : ℝ) : Prop :=
  p.B t q = c.α t + Real.sin q * u ∧
  l.β t q = p.L t q/2 + Real.cos q * u ∧
  p.V t q = -c.α t * (p.y t q + p.J t q) + u * p.K t q

theorem exact (h : p.Law t q) : p.System t q (p.j t q) := by
  obtain ⟨m,v⟩ := h
  have a : p.B t q = c.α t + Real.sin q * p.j t q := by
    unfold j
    linear_combination -(p.B t q - c.α t) * Real.sin_sq_add_cos_sq q -
      Real.cos q * m
  have b : p.C t q = Real.cos q * p.j t q := by
    unfold j
    linear_combination -p.C t q * Real.sin_sq_add_cos_sq q +
      Real.sin q * m
  refine ⟨a,?_,?_⟩
  · unfold C at b
    linarith only [b]
  · rw [v,a,b,K]
    ring

theorem unique {u : ℝ} (h : p.System t q u) : u = p.j t q := by
  rw [j,C,h.1,h.2.1]
  linear_combination -u * Real.sin_sq_add_cos_sq q

theorem iff_system : p.Law t q ↔ ∃! u, p.System t q u := by
  refine ⟨fun h => ⟨p.j t q,p.exact t q h,fun _ e => p.unique t q e⟩,?_⟩
  rintro ⟨u,⟨a,b,d⟩,_⟩
  unfold Law C
  rw [a,b,d,K]
  constructor <;> ring

theorem turn (h : p.Law t q) (n : Real.sin q = 0) :
    p.B t q = c.α t ∧ p.z t q ≠ 0 := by
  have m := p.speed t q
  rw [M,n] at m
  refine ⟨by simpa only [n,zero_mul,add_zero] using (p.exact t q h).1,?_⟩
  intro r
  rw [r] at m
  norm_num at m

end Graph

end MigrationGeometry.Chart
#print axioms MigrationGeometry.Chart.Graph.exact
#print axioms MigrationGeometry.Chart.Graph.iff_system
#print axioms MigrationGeometry.Chart.Graph.turn
