import SolitonClassification.Limits.QuadraticPrimitive

/-! # Pass the entire averaged residual to known phase products -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

theorem against_correction {F H f : Wave} {c : ℝ} (a : Diff H (F-c • (1:Wave)))
    (z : avg f=0) : avg (F*(-integral f))=pair H f := by
  have e := correction_parts a z
  rw [sub_mul,smul_mul_assoc,one_mul,map_sub,map_smul,map_neg,integral_mean,neg_zero,
    smul_zero,sub_zero] at e
  exact e

def residual (q : Quad) (x y : ℝ) :=
  X₁ x y*q.correction.dx x y+X₂ x y*q.correction.dy x y+
    W x y*q.correction.val x y+fast x y*(-q.val x y)

theorem phase_transfer (q : Quad) (a : q.centered) (x y : ℝ) :
    avg (W x y*q.correction.val x y)+avg (fast x y*(-q.val x y))=
    avg (B₁ x y*q.correction.val x y) := by
  have e := (fast_d x y).parts (q.correction_diff a x y)
  rw [e,sub_mul,map_sub];ring

theorem residual_mean (q : Quad) (a : q.centered) (x y : ℝ) :
    avg (residual q x y)=principal q x y := by
  obtain ⟨i,j,k⟩ := q.means a x y
  rw [residual,map_add,map_add,map_add,add_assoc,phase_transfer q a,q.correction_dx,
    q.correction_dy,q.correction_val,against_correction (H₁_d x y) j,
    against_correction (H₂_d x y) k,against_correction (H₃_d x y) i]
  rfl

theorem cross_mean (q : Quad) (a : q.centered) (x y : ℝ) :
    avg (B₂ x y*q.correction.val x y)=crossTerm q x y := by
  rw [q.correction_val,against_correction (H₄_d x y) (q.means a x y).1]
  rfl

def secondRe (x y : ℝ) :=
  residual realSource x y-B₂ x y*imagSource.correction.val x y

def secondIm (x y : ℝ) :=
  residual imagSource x y+B₂ x y*realSource.correction.val x y

theorem second_mean (x y : ℝ) :
    avg (secondRe x y)=drift.re x y ∧ avg (secondIm x y)=drift.im x y := by
  rw [secondRe,secondIm,map_sub,map_add,residual_mean _ real_centered,
    residual_mean _ imag_centered,cross_mean _ real_centered,cross_mean _ imag_centered]
  exact ⟨cubic_real x y,cubic_imag x y⟩

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.residual_mean
#print axioms ClosedSimilarity.Limits.Selected.second_mean
