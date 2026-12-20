import SolitonClassification.Transverse.DefectSamples

/-! # An absolute constant for both derivative and endpoint estimates -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

structure UniformCost (C : ℝ) : Prop where
  large : 1 ≤ C
  tensor : ∀ {L q c} (p : Trip L q c) {t}, t ∈ Icc 0 rightTime → ‖p.tensorPrim t‖ ≤ C
  cross : ∀ {L q c} (p : Trip L q c) {t}, t ∈ Icc 0 rightTime → |(p.crossPrim t).im| ≤ C
  dtensor : ∀ {L q c} (p : Trip L q c) {t}, t ∈ Icc 0 rightTime → ‖p.tensorDefect t‖ ≤ C
  dcross : ∀ {L q c} (p : Trip L q c) {t}, t ∈ Icc 0 rightTime → |p.crossDefect t| ≤ C

theorem uniform_cost : ∃ C, UniformCost C := by
  obtain ⟨a,d,e⟩ := Sample.shape
  obtain ⟨b,f,g⟩ := Sample.area
  obtain ⟨c,h,j⟩ := Sample.shape_defect
  obtain ⟨l,m,r⟩ := Sample.area_defect
  refine ⟨a+b+c+l,?_⟩
  constructor <;> intros
  · linarith
  · rename_i _ _ _ p t i
    exact (e ⟨_,_,_,p,t,i⟩).trans (by linarith)
  · rename_i _ _ _ p t i
    exact (Complex.abs_im_le_norm _).trans ((g ⟨_,_,_,p,t,i⟩).trans (by linarith))
  · rename_i _ _ _ p t i
    exact (j ⟨_,_,_,p,t,i⟩).trans (by linarith)
  · rename_i _ _ _ p t i
    have y := r ⟨_,_,_,p,t,i⟩
    rw [Complex.norm_real,Real.norm_eq_abs] at y
    exact y.trans (by linarith)

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.uniform_cost
