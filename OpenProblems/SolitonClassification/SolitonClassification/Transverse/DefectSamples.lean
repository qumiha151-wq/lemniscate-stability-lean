import SolitonClassification.Transverse.PrimitiveSamples

/-! # Uniform numerator bounds at every oscillator phase -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

namespace Sample
open Bounded

theorem shape : Bounded (fun x => x.p.tensorPrim x.t) :=
  (((fixed 2).mul point).mul path).add (((fixed (6*γ)).mul axis).mul pair)

theorem tensor_error : Bounded (fun x => x.p.tensorRest x.t) :=
  (((((fixed 2).mul scale_sq).mul tangent).mul path).add
    (((fixed 2).mul point).mul tailY)).add
    ((fixed (6*γ)).mul ((spin.mul pair).add (axis.mul tailW)))

theorem area : Bounded (fun x => x.p.crossPrim x.t) :=
  (pair.star.mul point).add (stress.star.mul path)

theorem cross_error : Bounded (fun x => x.p.crossRest x.t) :=
  (((tailW.star.mul point).add ((scale_sq.mul pair.star).mul tangent)).add
    ((scale_sq.mul (((force.mul (fixed Complex.I)).mul tangent).star)).mul path)).add
    (stress.star.mul tailY)

theorem shape_defect : Bounded (fun x => x.p.tensorDefect x.t) :=
  ((shape.mul v).mul force).sub tensor_error

theorem area_defect : Bounded (fun x => (x.p.crossDefect x.t:ℂ)) := by
  have d := (((((fixed 2).mul area).mul v).mul force).sub cross_error)
  obtain ⟨C,j,a⟩ := d
  refine ⟨C,j,fun x => ?_⟩
  rw [Complex.norm_real,Real.norm_eq_abs]
  apply le_trans _ ((Complex.abs_im_le_norm _).trans (a x))
  simp [Trip.crossDefect,Complex.mul_im]

end Sample

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Sample.area_defect
#print axioms ClosedSimilarity.Limits.Ray.Sample.shape_defect
