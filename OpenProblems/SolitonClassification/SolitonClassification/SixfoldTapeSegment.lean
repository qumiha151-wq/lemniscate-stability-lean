import SolitonClassification.SixfoldInitialSector
import SolitonClassification.Reflected.Trace

/-! Strengthen the integer Taylor segments by a uniform strictly interior margin. -/
namespace ClosedSimilarity.AxisReturn.Sixfold.Tape
open Set SolitonClassification.Rotating SolitonClassification.Reflected
open SolitonClassification.Rotating.UniversalMajorant
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem step_margin {a : State} (ha : a∈innerTube) {t : ℝ} (ht : 0≤t) (hT : t≤1/125) :
    outerTubeMargin (Flow t a) (1/100) := by
  have b (i : Fin 6) : |Flow t a i|≤coordinateSpeed i*t+|a i| := by
    have hd := supportFlow_coordinate_displacement 1 (by norm_num) a t i
    rw [abs_of_nonneg ht] at hd
    calc |Flow t a i| = |(Flow t a i-a i)+a i| := by rw [sub_add_cancel]
         _ ≤ |Flow t a i-a i|+|a i| := abs_add_le _ _
         _ ≤ _ := add_le_add hd le_rfl
  obtain ⟨a0,a1,a2,a3,a4⟩ := ha
  have b0 := b 0;have b1 := b 1;have b2 := b 2;have b3 := b 3;have b4 := b 4
  change |Flow t a 0|≤36*t+|a 0| at b0
  change |Flow t a 1|≤40*t+|a 1| at b1
  change |Flow t a 2|≤75*t+|a 2| at b2
  change |Flow t a 3|≤75*t+|a 3| at b3
  change |Flow t a 4|≤0*t+|a 4| at b4
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩

structure Chain (h : ℚ) (b c : Box) (duration : ℝ) : Prop where
  endpoint : ∀ a,BoxContains b a → BoxContains c (Flow duration a)
  margin : ∀a,BoxContains b a → ∀t∈Icc 0 duration,outerTubeMargin (Flow t a) (1/100)

theorem Chain.single {b c : Box} {h : ℚ} (hh : h∈Icc 0 universalStepCap)
    (hb : boxSmall b) (hc : advance h b=c) : Chain h b c (h:ℝ) := by
  refine ⟨(Segment.single hh hb hc).endpoint,?_⟩
  intro a ha t ht
  exact step_margin (boxSmall_sound ha hb) ht.1
    (ht.2.trans ((by exact_mod_cast hh.2 : (h:ℝ)≤(universalStepCap:ℝ)).trans universalStepCap_le_local))

theorem Chain.join {h : ℚ} {b c d : Box} {s t : ℝ}
    (first : Chain h b c s) (last : Chain h c d t) : Chain h b d (s+t) := by
  constructor
  · intro a ha;rw [flow_restart];exact last.endpoint _ (first.endpoint a ha)
  · intro a ha u hu
    by_cases x : u≤s
    · exact first.margin a ha u ⟨hu.1,x⟩
    · have ht := last.margin _ (first.endpoint a ha) (u-s) ⟨by linarith,by linarith [hu.2]⟩
      simpa only [←flow_restart,add_sub_cancel_left,add_sub_cancel] using ht

#print axioms Chain.single
#print axioms Chain.join
end
end ClosedSimilarity.AxisReturn.Sixfold.Tape
