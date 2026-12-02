import SolitonClassification.SixfoldTimeColumn
import SolitonClassification.SixfoldFinalVariationBoxes

/-! Existence of the actual sixfold homothetic expander from both integer state traces and its two moving-endpoint variations. -/
noncomputable section
namespace ClosedSimilarity.AxisReturn.Sixfold.Tape
open Set SolitonClassification.Rotating SolitonClassification.Rotating.NormalEvolution
open SolitonClassification.Reflected (BoxContains boxFn mesh)
set_option backward.isDefEq.respectTransparency false

theorem column_d_entries {u : Triple} (z : BoxContains dFinal (column u (basis 0) (u 2))) :
    ∀i : Fin 3,|endpointColumn u (basis 0) i-reference i 0|≤1/100 := by
  let x := column u (basis 0) (u 2)
  have v := z 1;have q := z 3;have a := z 5
  change (boxFn dFinal 1).Contains mesh (x 1) at v
  change (boxFn dFinal 3).Contains mesh (x 3) at q
  change (boxFn dFinal 5).Contains mesh (x 5) at a
  norm_num [boxFn,dFinal,mesh,FixedBall.Contains,FixedBall.toRational,RationalBall.Contains,abs_le] at v q a
  have E : endpointColumn u (basis 0)=![8*x 1,x 3,x 5] := by
    ext i;fin_cases i <;> simp [endpointColumn,physicalPart,basis,x]
  rw [E];intro i;fin_cases i
  · change |8*x 1-0.358|≤1/100;rw [abs_le];constructor <;> linarith
  · change |x 3-(-0.718)|≤1/100;rw [abs_le];constructor <;> linarith
  · change |x 5-0.023|≤1/100;rw [abs_le];constructor <;> linarith

theorem column_k_entries {u : Triple} (z : BoxContains kFinal (column u (basis 1) (u 2))) :
    ∀i : Fin 3,|endpointColumn u (basis 1) i-reference i 1|≤1/100 := by
  let x := column u (basis 1) (u 2)
  have v := z 1;have q := z 3;have a := z 5
  change (boxFn kFinal 1).Contains mesh (x 1) at v
  change (boxFn kFinal 3).Contains mesh (x 3) at q
  change (boxFn kFinal 5).Contains mesh (x 5) at a
  norm_num [boxFn,kFinal,mesh,FixedBall.Contains,FixedBall.toRational,RationalBall.Contains,abs_le] at v q a
  have E : endpointColumn u (basis 1)=![8*x 1,x 3,x 5] := by
    ext i;fin_cases i <;> simp [endpointColumn,physicalPart,basis,x]
  rw [E];intro i;fin_cases i
  · change |8*x 1-7.862|≤1/100;rw [abs_le];constructor <;> linarith
  · change |x 3-3.738|≤1/100;rw [abs_le];constructor <;> linarith
  · change |x 5-(-3.242)|≤1/100;rw [abs_le];constructor <;> linarith

#print axioms column_d_entries
#print axioms column_k_entries
end ClosedSimilarity.AxisReturn.Sixfold.Tape
