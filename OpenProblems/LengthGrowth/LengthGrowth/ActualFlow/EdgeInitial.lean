import LengthGrowth.ActualFlow.EdgeH2
import LengthGrowth.ActualFlow.EdgeCausal

/-! Only the right chart has a zero initial trace. It is a consequence
of the energy sign on negative times, not a constraint on the inverse. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Edge
set_option maxHeartbeats 750000

variable {V : Submodule ℂ Jet} {A : V →L[ℂ] H} {η : ℝ} {g : Forcing}
  {p : Time V} {q : Time H} {U : ℝ → Fin 3 → H}

theorem LowTrace.unique {W : ℝ → Fin 3 → H} (hu : LowTrace p U) (hw : LowTrace p W) :
    U = W := by
  refine Measure.eq_of_ae_eq (μ := volume) ?_ hu.1 hw.1
  filter_upwards [hu.2,hw.2] with t he hf
  exact funext fun i => (he i).trans (hf i).symm

theorem LowTrace.real (hu : LowTrace p U) (h : Response A η g p q)
    (t : ℝ) (i : Fin 3) : realH (U t i) = U t i := by
  have hc := (continuous_apply i).comp hu.1
  have he : (fun t => realH (U t i)) =ᵐ[volume] (fun t => U t i) := by
    filter_upwards [hu.2,h.real] with t ht hr
    rw [ht,hr]
  exact congrFun (Measure.eq_of_ae_eq he (realH.continuous.comp hc) hc) t

theorem Response.support {p : Time E} (h : Response evenA η g p q) (hη : η ≤ 7/16) :
    ∀ᵐ t ∂volume, t ≤ 0 → p t = 0 ∧ q t = 0 := by
  obtain ⟨W,hc,ha,hi⟩ := h.primitive
  have hm : MemLp W 2 volume :=
    ((readJet evenDomain 0).comp_memLp' (Lp.memLp p)).ae_eq ha.symm
  have hz := causal hc hm (rate_mem η p q) hi (h.negative hη ha)
  filter_upwards [ha,h.rhs] with t ht he
  intro hneg
  have hp := even_unique (p t) (ht.symm.trans (hz t hneg))
  refine ⟨hp,?_⟩
  rw [he,data,indicator_of_notMem (show t ∉ Ioi 0 from not_lt.mpr hneg),hp,map_zero,add_zero]

theorem LowTrace.initial {p : Time E} (hu : LowTrace p U) (h : Response evenA η g p q)
    (hη : η ≤ 7/16) (t : ℝ) (ht : t ≤ 0) : U t = 0 := by
  have he : U =ᵐ[volume.restrict (Icc (t-1) t)] fun _ => 0 := by
    filter_upwards [ae_restrict_of_ae hu.2,ae_restrict_of_ae (h.support hη),
      ae_restrict_mem measurableSet_Icc] with s hs he hs'
    funext i
    rw [hs,(he (hs'.2.trans ht)).1]
    rfl
  exact Measure.eqOn_Icc_of_ae_eq volume (by linarith : t-1 ≠ t) he
    hu.1.continuousOn continuousOn_const ⟨by linarith,le_rfl⟩

end LengthGrowth.RotatingFront.Rows.Edge

#print axioms LengthGrowth.RotatingFront.Rows.Edge.LowTrace.initial
#print axioms LengthGrowth.RotatingFront.Rows.Edge.LowTrace.real
#print axioms LengthGrowth.RotatingFront.Rows.Edge.LowTrace.unique
