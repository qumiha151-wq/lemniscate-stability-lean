import SolitonClassification.AxisPackedEndpoint

namespace ClosedSimilarity.AxisReturn.PackedDigits
open Set SolitonClassification.Rotating SolitonClassification.Reflected
open SolitonClassification.Rotating.UniversalMajorant ClosedSimilarity.AxisReturn.Sixfold.Tape

def StateData (H A : ℤ) (N pad : ℕ) (h : ℚ) (st : Rows) (sq : Series) (b c : Box) : Prop :=
  stateCheck H A mesh N st sq ∧ st.initialBox=b ∧ st.filledBox N pad (FixedBall.ofRat mesh h)=c

instance (H A : ℤ) (N pad : ℕ) (h : ℚ) (st : Rows) (sq : Series) (b c : Box) :
    Decidable (StateData H A N pad h st sq b c) := by unfold StateData; infer_instance

def ColumnData (H A : ℤ) (h : ℚ) (st : Rows) (sq : Series) (w : Rows) (v ve : Box) : Prop :=
  columnCheck H A mesh order st sq w ∧ w.initialBox=v ∧
    w.filledBox order (10^12) (FixedBall.ofRat mesh h)=ve

instance (H A : ℤ) (h : ℚ) (st : Rows) (sq : Series) (w : Rows) (v ve : Box) :
    Decidable (ColumnData H A h st sq w v ve) := by unfold ColumnData; infer_instance

lemma state_chain {H A : ℤ} {N pad : ℕ} {h ε : ℚ} {st : Rows} {sq : Series} {b c : Box}
    (hh : h∈Icc 0 universalStepCap) (small : boxSmall b) (r : StateData H A N pad h st sq b c)
    (e0 : 0≤ε) (e1 : ε≤1) (res : stateResidualAtCap N≤ε)
    (exc : (19/2)*(stateScalarValueAtCap N-1)≤129/250) (budget : 2*ε*universalStepCap≤(pad:ℚ)/mesh) :
    Chain h b c (h:ℝ) := by
  have ht : (h:ℝ) ∈ Icc 0 (universalStepCap:ℝ) := ⟨by exact_mod_cast hh.1,by exact_mod_cast hh.2⟩
  constructor
  · intro a ha
    rw [← r.2.2]
    exact state_endpoint r.1 r.2.1 e0 e1 res exc budget ha (boxSmall_sound ha small)
      ht (FixedBall.contains_ofRat (by norm_num [mesh]) h)
  · intro a ha t ht'
    exact step_margin (boxSmall_sound ha small) ht'.1
      (ht'.2.trans (ht.2.trans universalStepCap_le_local))

theorem precise_center {H A : ℤ} {h : ℚ} {b c : Box} (hh : h∈Icc 0 universalStepCap)
    (small : boxSmall b) (st : Rows) (sq : Series) (r : StateData H A 26 1000 h st sq b c) :
    Chain h b c (h:ℝ) :=
  state_chain (ε:=6/10^24) hh small r (by norm_num) (by norm_num) center26_budget.1 center26_budget.2
    (by norm_num [mesh,universalStepCap])

theorem joint {H A : ℤ} {h : ℚ} {b c v ve w we : Box} (hh : h∈Icc 0 universalStepCap)
    (small : boxSmall b) (vsmall : columnSmall v) (wsmall : columnSmall w)
    (st : Rows) (sq : Series) (u z : Rows) (r : StateData H A order (10^9) h st sq b c)
    (fu : ColumnData H A h st sq u v ve) (fz : ColumnData H A h st sq z w we) :
    Joint h b c v ve w we (h:ℝ) := by
  have ht : (h:ℝ) ∈ Icc 0 (universalStepCap:ℝ) := ⟨by exact_mod_cast hh.1,by exact_mod_cast hh.2⟩
  let C := state_chain (ε:=6/10^18) hh small r (by norm_num) (by norm_num) scalar_budget.1
    scalar_budget.2 (by norm_num [mesh,universalStepCap])
  refine ⟨C,?_,?_⟩ <;> constructor
  · exact C.endpoint
  · intro a ha
    exact (innerTube_supportFlow_hasFDerivAt 1 (by norm_num) (boxSmall_sound ha small)
      ⟨ht.1,ht.2.trans universalStepCap_le_local⟩).differentiableAt
  · intro a v' ha hv
    rw [←fu.2.2]
    exact column_endpoint r.1 fu.1 r.2.1 fu.2.1 ha hv (boxSmall_sound ha small) vsmall
      ht (FixedBall.contains_ofRat (by norm_num [mesh]) h)
  · exact C.endpoint
  · intro a ha
    exact (innerTube_supportFlow_hasFDerivAt 1 (by norm_num) (boxSmall_sound ha small)
      ⟨ht.1,ht.2.trans universalStepCap_le_local⟩).differentiableAt
  · intro a w' ha hw
    rw [←fz.2.2]
    exact column_endpoint r.1 fz.1 r.2.1 fz.2.1 ha hw (boxSmall_sound ha small) wsmall
      ht (FixedBall.contains_ofRat (by norm_num [mesh]) h)

#print axioms precise_center
#print axioms joint
end ClosedSimilarity.AxisReturn.PackedDigits
