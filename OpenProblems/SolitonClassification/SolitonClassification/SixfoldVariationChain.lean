import SolitonClassification.SixfoldVariationStep
import SolitonClassification.SixfoldTapeSegment

/-! Compose the derivatives of genuine support-flow maps on successive reflected steps. -/
namespace ClosedSimilarity.AxisReturn.Sixfold.Tape
open Set SolitonClassification.Rotating SolitonClassification.Reflected
open SolitonClassification.Rotating.UniversalMajorant
noncomputable section

theorem column_flow_restart {a : State} {s t : ℝ} (v : State)
    (hs : DifferentiableAt ℝ (Flow s) a) (ht : DifferentiableAt ℝ (Flow t) (Flow s a)) :
    fderiv ℝ (Flow (s+t)) a v=fderiv ℝ (Flow t) (Flow s a) (fderiv ℝ (Flow s) a v) := by
  have eq : Flow (s+t)=(Flow t)∘(Flow s) := funext fun x => flow_restart x s t
  rw [eq,fderiv_comp a ht hs]
  rfl

structure ColumnChain (h : ℚ) (b c w z : Box) (duration : ℝ) : Prop where
  endpoint : ∀a, BoxContains b a → BoxContains c (Flow duration a)
  differentiable : ∀a, BoxContains b a → DifferentiableAt ℝ (Flow duration) a
  transport : ∀a v, BoxContains b a → BoxContains w v →
    BoxContains z (fderiv ℝ (Flow duration) a v)

private theorem diff_step {a : State} {t : ℝ} (ha : a∈innerTube)
    (ht : t∈Icc 0 (universalStepCap:ℝ)) : DifferentiableAt ℝ (Flow t) a :=
  (innerTube_supportFlow_hasFDerivAt 1 (by norm_num) ha ⟨ht.1,ht.2.trans universalStepCap_le_local⟩).differentiableAt

theorem ColumnChain.single_of_chain {h : ℚ} {b c w z : Box} (first : Chain h b c (h:ℝ))
    (hh : h∈Icc 0 universalStepCap) (hb : boxSmall b) (hw : columnSmall w)
    (hz : advanceColumn h b w=z) : ColumnChain h b c w z (h:ℝ) := by
  refine ⟨first.endpoint,fun a ha => diff_step (boxSmall_sound ha hb)
      ⟨by exact_mod_cast hh.1,by exact_mod_cast hh.2⟩,?_⟩
  intro a v ha hv
  rw [←hz]
  exact advanceColumn_sound ha hv (boxSmall_sound ha hb) hw hh

theorem ColumnChain.single {h : ℚ} {b c w z : Box} (hh : h∈Icc 0 universalStepCap)
    (hb : boxSmall b) (hc : advance h b=c) (hw : columnSmall w)
    (hz : advanceColumn h b w=z) : ColumnChain h b c w z (h:ℝ) :=
  single_of_chain (Chain.single hh hb hc) hh hb hw hz

theorem ColumnChain.join {h : ℚ} {b c d w z y : Box} {s t : ℝ}
    (first : ColumnChain h b c w z s) (last : ColumnChain h c d z y t) :
    ColumnChain h b d w y (s+t) := by
  constructor
  · intro a ha
    rw [flow_restart]
    exact last.endpoint _ (first.endpoint a ha)
  · intro a ha
    have eq : Flow (s+t)=(Flow t)∘(Flow s) := funext fun x => flow_restart x s t
    rw [eq]
    exact (last.differentiable _ (first.endpoint a ha)).comp a (first.differentiable a ha)
  · intro a v ha hv
    have middle := first.endpoint a ha
    rw [column_flow_restart v (first.differentiable a ha) (last.differentiable _ middle)]
    exact last.transport _ _ middle (first.transport a v ha hv)

theorem ColumnChain.variable_last {h : ℚ} {b c w z : Box} {s t : ℝ} {a v : State} {th : FixedBall}
    (first : ColumnChain h b c w z s) (hc : boxSmall c) (hz : columnSmall z)
    (ht : t∈Icc 0 (universalStepCap:ℝ)) (hball : th.Contains mesh t)
    (ha : BoxContains b a) (hv : BoxContains w v) :
    BoxContains (advanceColumnOn th c z) (fderiv ℝ (Flow (s+t)) a v) := by
  have middle := first.endpoint a ha
  have inside := boxSmall_sound middle hc
  rw [column_flow_restart v (first.differentiable a ha) (diff_step inside ht)]
  exact advanceColumnOn_sound middle (first.transport a v ha hv) inside hz ht hball

#print axioms ColumnChain.join
#print axioms ColumnChain.variable_last
end
end ClosedSimilarity.AxisReturn.Sixfold.Tape

