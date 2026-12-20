import SolitonClassification.Cycles.ScaleSelection

/-! # Simultaneous arclength, image, oscillation and energy estimates -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Cycles
open Reflection SlowStress Mirror
def inflectionLimit (r : ℝ) (N : ℕ) := 2*N*(1+r^2)*kappaStar

def energyLimit (r : ℝ) (N : ℕ) := γ*(N/omega0*ovalMoment r 3)

structure Fit (r ε : ℝ) (N : ℕ) (p : Profile) : Prop extends NearOutline r ε N p where
  density : |p.inflections 0 p.length-inflectionLimit r N|<ε
  energy : |p.energy-energyLimit r N|<ε

theorem high_fit {δ ε : ℝ} (d : 0<δ) (j : 0<ε) {N : ℕ} (i : 0<N) (r : ℝ) :
    ∃ R, ∀ p : Profile, R≤p.H → δ≤p.minimumStress → |p.rotation|=N*(2*π) →
      Selects r p → Fit r ε N p := by
  apply by_large_sequence
  intro p h z
  push Not at z
  obtain ⟨φ,Y,W,L,_,a,l,e,_,m,g,y⟩ :=
    fixed_turn d h (fun n => stress_lower (z n).1) N (fun n => (z n).2.1)
  have b := read_selected a e l (fun n => (z (φ n)).2.2.1)
  have k := lap_limit i (fun n => (z (φ n)).2.1) a e l m j
  obtain ⟨n,t,u,f⟩ := (k.and ((Metric.tendsto_nhds.mp g.changes ε j).and
    (Metric.tendsto_nhds.mp y ε j))).exists
  apply (z (φ n)).2.2.2
  rw [←b]
  exact ⟨t,by rw [←Real.dist_eq];exact u,by rw [←Real.dist_eq];exact f⟩

end Cycles

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.high_fit
