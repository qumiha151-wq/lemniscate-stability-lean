import Migration.Carrier.WidthSide
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Differentiation of a cell integral using a compact parameter strip -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

theorem section_cont {F : ℝ → ℝ → ℝ} {x : ℝ}
    (h : ∀ s, ContinuousAt (Function.uncurry F) (x,s)) : Continuous (F x) :=
  continuous_iff_continuousAt.mpr fun s =>
    (h s).comp (x := s) (f := fun s => (x,s)) (continuousAt_const.prodMk continuousAt_id)

theorem cell_integral_d {F G : ℝ → ℝ → ℝ} {t : ℝ}
    (h : ∀ᶠ x in 𝓝 t, ∀ s, ContinuousAt (Function.uncurry F) (x,s) ∧
      ContinuousAt (Function.uncurry G) (x,s) ∧ HasDerivAt (fun u => F u s) (G x s) x) :
    HasDerivAt (fun x => ∫ s in (0:ℝ)..2*π, F x s) (∫ s in (0:ℝ)..2*π, G t s) t := by
  obtain ⟨b,c,_,m,k⟩ := exists_Icc_mem_subset_of_mem_nhds h
  have d : ContinuousOn (Function.uncurry G) (Icc b c ×ˢ cell) :=
    fun z r => (k r.1 z.2).2.1.continuousWithinAt
  obtain ⟨B,u⟩ := (isCompact_Icc.prod cell_compact).exists_bound_of_continuousOn d
  have v : ∀ᶠ x in 𝓝 t, Continuous (F x) :=
    h.mono fun x w => section_cont fun s => (w s).1
  have y : Continuous (G t) := section_cont fun s => (h.self_of_nhds s).2.1
  simp only [intervalIntegral.integral_of_le period_pos.le]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G)
    (bound := fun _ => B) m (v.mono fun _ a => a.aestronglyMeasurable)
    v.self_of_nhds.integrableOn_Ioc y.aestronglyMeasurable ?_
    continuous_const.integrableOn_Ioc ?_).2
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s l x j
    exact u (x,s) ⟨j,Ioc_subset_Icc_self l⟩
  exact Eventually.of_forall fun s x j => (k j s).2.2

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.cell_integral_d
