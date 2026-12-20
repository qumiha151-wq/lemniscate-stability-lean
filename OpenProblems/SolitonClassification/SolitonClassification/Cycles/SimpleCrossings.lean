import SolitonClassification.Cycles.PrimitiveCounts

/-! # Simple curvature zeros and the count in every geometric period -/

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

theorem simple_zeros {p : Profile} {δ : ℝ} (d : 0<δ) (b : δ≤p.minimumStress)
    {s : ℝ} (k : p.c.k s=0) : p.c.v s≠0 := by
  intro y
  obtain ⟨_,_,_,f⟩ := p.least_stress
  have u := d.trans_le (b.trans (f (slowAt p s)))
  rw [Origin.stress,recovered_time,relativeStress,Radius.stress] at u
  simp [k,y] at u

theorem count_exists {p : Profile} (g : p.slow.Chart) {N : ℕ}
    (y : |p.rotation|=N*(2*π)) :
    ∃ M : ℕ, 0<M ∧ Mirror.Counted N M p ∧
      ∀ s, (Ico s (s+p.c.period) ∩ {x | p.c.k x=0}).Finite ∧
        (Ico s (s+p.c.period) ∩ {x | p.c.k x=0}).ncard=2*M := by
  obtain ⟨M,b⟩ := p.runs p.lap g
  have w : p.A*p.length=p.c.period := by rw [Profile.length,mul_div_cancel₀ _ p.Ap.ne']
  refine ⟨M,b.positive,⟨y,fun s => ?_⟩,fun s => ?_⟩
  · simpa only [w] using (b.anywhere Subset.rfl (fun _ a => a.1) s).2
  simpa only [w] using b.anywhere (Z:={x | p.c.k x=0}) (fun _ a => a.1) Subset.rfl s

end Cycles

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.simple_zeros
#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.count_exists
