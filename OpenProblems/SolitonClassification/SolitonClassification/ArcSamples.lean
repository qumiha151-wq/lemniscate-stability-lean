import SolitonClassification.ArcPool

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments.Shooting
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

open Marked
variable {m : Marked} {s : ℝ}

theorem constant_triple (a : m.Anchored) (h : m.FlatBend) (s : ℝ) :
    m.triple s=m.triple 0 := by
  have f (t : ℝ) : m.across t= -(m.curve.k 0^3/2) := by
    have z : m.curve.v=fun _ => 0 := funext (flat_iff_v.mp h)
    have d := (m.v_rate t).deriv
    rw [z,deriv_const,h t] at d
    linarith
  have g : m.along s=m.along 0 := by
    have d := m.flat_drift h s
    have u := m.flat_drift h 0
    rw [f,a.scale] at d u
    linarith
  rw [triple,triple,h s,g,f,f]

theorem sample_peak (a : m.Anchored) (h : m.curve.v s=0) :
    ∃ t∈pool m.signature, m.triple s=m.triple t := by
  by_cases g : equilibrium m.signature
  · exact ⟨0,zero_in_pool a,constant_triple a ((equilibrium_iff a).mp g) s⟩
  have f : Function.Periodic (fun u => (m.triple u,m.curve.v u)) m.curve.period :=
    fun u => Prod.ext (m.triple_period u) (m.curve.periodic_v u)
  obtain ⟨t,ht,e⟩ := f.exists_mem_Ico₀ m.curve.period_pos s
  refine ⟨t,⟨?_,fun k => (g k).elim⟩,congrArg Prod.fst e⟩
  unfold stationary
  rw [from_anchor a]
  exact ⟨⟨ht.1,ht.2.le⟩,(congrArg Prod.snd e).symm.trans h⟩

end ClosedSimilarity.ShapeMoments.Shooting
#print axioms ClosedSimilarity.ShapeMoments.Shooting.constant_triple
#print axioms ClosedSimilarity.ShapeMoments.Shooting.sample_peak
