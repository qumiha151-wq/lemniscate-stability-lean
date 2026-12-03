import SolitonClassification.AxisHalfInflectionCriterion
import SolitonClassification.AxisTerminalBoxes
import SolitonClassification.ZeroWideStep

namespace ClosedSimilarity.AxisReturn.ZeroAngle
noncomputable section
open Set SolitonClassification.Rotating SolitonClassification.Reflected
open Sixfold.Tape Sixfold.Tape.HalfArc
set_option backward.isDefEq.respectTransparency false

private theorem slope_bound {x : State} (hx : x∈outerTube) (hk : |x 0|≤1) :
    |field x 1|≤2 := by
  obtain ⟨_,_,p,q,b⟩ := hx
  change |-(x 0)^3/16-x 2/8-x 4*x 3/8|≤2
  calc
    _ ≤ |-(x 0)^3/16|+|x 2/8|+|x 4*x 3/8| := by
      exact (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ = |x 0|^3/16+|x 2|/8+|x 4| * |x 3|/8 := by simp [abs_div,abs_mul,abs_pow]
    _ ≤ (1:ℝ)^3/16+(17/2)/8+(1/50)*(17/2)/8 := by gcongr
    _ ≤ _ := by norm_num

theorem middle_cell {b c : Box} (K : HalfArc.CoordinateChain wideTick 0 (-1) 1 b c (wideTick:ℝ))
    (left : MatrixCertificate.near (boxFn b 1) (-137/1000) (1/50)) :
    HalfArc.CoordinateChain wideTick 1 (-5) (-1/100) b c (wideTick:ℝ) := by
  refine ⟨K.state,?_⟩
  intro a ha t ht
  have f (s : ℝ) (hs : s∈Icc 0 (wideTick:ℝ)) :
      HasDerivAt (fun s => Flow s a 1) (field (Flow s a) 1) s ∧ |field (Flow s a) 1|≤2 := by
    have tube : Flow s a ∈outerTube := outerTube_of_margin (K.state.margin a ha s hs) (by simp)
    have d := hasDerivAt_pi.mp (supportFlow_derivative 1 (by norm_num) a s) 1
    have bd := K.bounds a ha s hs
    refine ⟨?_,slope_bound tube (abs_le.mpr ⟨by exact_mod_cast bd.1,by exact_mod_cast bd.2⟩)⟩
    simpa only [signedClippedField,one_smul,clippedField_eq tube] using d
  have h0 : (0:ℝ)∈Icc 0 (wideTick:ℝ) := ⟨le_rfl,ht.1.trans ht.2⟩
  have dist := (convex_Icc ..).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs => (f s hs).1.hasDerivWithinAt) (fun s hs => (f s hs).2) h0 ht
  change |Flow t a 1-Flow 0 a 1|≤2*|t-0| at dist
  rw [show Flow 0 a=a from supportFlow_zero _ _ _,sub_zero,abs_of_nonneg ht.1] at dist
  have ini := MatrixCertificate.near_sound (ha 1) left
  norm_num [abs_le] at ini
  have h := ht.2
  norm_num [wideTick] at h
  norm_num [mem_Icc];constructor <;> linarith [(abs_le.mp dist).1,(abs_le.mp dist).2]

#print axioms middle_cell
end
end ClosedSimilarity.AxisReturn.ZeroAngle
