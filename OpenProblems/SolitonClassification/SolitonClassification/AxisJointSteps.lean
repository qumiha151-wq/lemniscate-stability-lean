import SolitonClassification.AxisStateInterval
import SolitonClassification.SixfoldVariationChain

/-! State and two genuine differential columns on each common physical step. -/
namespace ClosedSimilarity.AxisReturn.Sixfold.Tape
open Set SolitonClassification.Rotating SolitonClassification.Reflected
open SolitonClassification.Rotating.UniversalMajorant
noncomputable section

theorem Chain.precise_center {h : ℚ} {b c : Box} (hh : h∈Icc 0 universalStepCap)
    (hb : boxSmall b) (hc : stateStepOn 26 1000 (FixedBall.ofRat mesh h) b=c) :
    Chain h b c (h:ℝ) := by
  constructor
  · intro a ha
    rw [←hc]
    exact center26_sound ha (boxSmall_sound ha hb) hh
  · intro a ha t ht
    exact step_margin (boxSmall_sound ha hb) ht.1
      (ht.2.trans ((by exact_mod_cast hh.2 : (h:ℝ)≤(universalStepCap:ℝ)).trans universalStepCap_le_local))

structure Joint (h : ℚ) (b c v ve w we : Box) (t : ℝ) : Prop where
  state : Chain h b c t
  first : ColumnChain h b c v ve t
  second : ColumnChain h b c w we t

theorem Joint.single {h : ℚ} {b c v ve w we : Box} (hh : h∈Icc 0 universalStepCap)
    (hb : boxSmall b) (hc : advance h b=c) (hv : columnSmall v) (hv' : advanceColumn h b v=ve)
    (hw : columnSmall w) (hw' : advanceColumn h b w=we) : Joint h b c v ve w we (h:ℝ) := by
  have state := Chain.single hh hb hc
  exact ⟨state,ColumnChain.single_of_chain state hh hb hv hv',
    ColumnChain.single_of_chain state hh hb hw hw'⟩

theorem Joint.join {h : ℚ} {b c d v u e w y f : Box} {s t : ℝ}
    (first : Joint h b c v u w y s) (last : Joint h c d u e y f t) :
    Joint h b d v e w f (s+t) :=
  ⟨first.state.join last.state,first.first.join last.first,first.second.join last.second⟩

theorem state_variable_last {h : ℚ} {b c : Box} {s t : ℝ} {a : State} {th : FixedBall}
    (C : Chain h b c s) (hc : boxSmall c) (ht : t∈Icc 0 (universalStepCap:ℝ))
    (hball : th.Contains mesh t) (ha : BoxContains b a) :
    BoxContains (stateStepOn 20 (10^9) th c) (Flow (s+t) a) := by
  rw [flow_restart]
  have hm := C.endpoint a ha
  exact stateStepOn_sound (ε:=6/10^18) (by norm_num) (by norm_num) scalar_budget.1 scalar_budget.2
    (by norm_num [mesh,universalStepCap]) hm (boxSmall_sound hm hc) ht hball

#print axioms Chain.precise_center
#print axioms Joint.join
#print axioms state_variable_last
end
end ClosedSimilarity.AxisReturn.Sixfold.Tape

