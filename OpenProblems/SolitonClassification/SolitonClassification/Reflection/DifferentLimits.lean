import SolitonClassification.Reflection.ImageLimits

/-! # The annulus and the ellipse with the same axes are a positive distance apart -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Reflection
open SlowStress

namespace Rings
open Axes Oval

theorem strict {a : ℝ} (i : a∈Ioo (0:ℝ) 1) :
    range (Oval.ellipse a) ⊂ annulus a := by
  have p := mul_pos D_pos i.1
  have h := mul_lt_of_lt_one_right D_pos i.2
  refine ⟨?_,?_⟩
  · rintro _ ⟨x,rfl⟩;exact radial i x
  intro v
  have k : ((D*a:ℝ):ℂ)∈annulus a := by
    change ‖((D*a:ℝ):ℂ)‖∈Icc (D*a) D
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos p]
    exact ⟨le_rfl,h.le⟩
  obtain ⟨ξ,e⟩ := v k
  have y : cos ξ=0 := by
    apply (mul_eq_zero.mp _).resolve_left p.ne'
    simpa only [Oval.ellipse,Complex.sub_im,Complex.ofReal_im,Complex.mul_im,
      Complex.ofReal_re,Complex.I_re,Complex.I_im,mul_one,mul_zero,add_zero,zero_sub,
      neg_eq_zero] using congrArg Complex.im e
  have r := radial_sq a ξ
  rw [e,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p,y,zero_pow (by decide : (2:ℕ)≠0),
    mul_zero,add_zero,show sin ξ^2=1 by simpa [y] using sin_sq_add_cos_sq ξ,mul_one] at r
  exact h.ne ((sq_eq_sq₀ p.le D_pos.le).mp r)

theorem separated {a : ℝ} (i : a∈Ioo (0:ℝ) 1) :
    0<Metric.hausdorffDist (range (Oval.ellipse a)) (annulus a) := by
  obtain ⟨k,h⟩ := compact_ellipse a
  obtain ⟨l,t⟩ := compact_annulus i
  have e := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded h t k.isBounded l.isBounded
  exact lt_of_le_of_ne Metric.hausdorffDist_nonneg (fun v =>
    (strict i).ne ((k.isClosed.hausdorffDist_zero_iff_eq l.isClosed e).mp v.symm))

end Rings

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Rings.strict
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Rings.separated
