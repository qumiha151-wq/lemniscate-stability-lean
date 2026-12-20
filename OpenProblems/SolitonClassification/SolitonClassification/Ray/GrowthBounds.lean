import SolitonClassification.Ray.RunStart

/-! # Polynomial bounds on an open expander from its slow initial data -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray
namespace Origin

variable {z : Motion} (p : Origin z)
include p

theorem point_bound (t : ℝ) : ‖z.Y t‖ ≤ 2+|t| := by
  have h : ‖z.Y t - z.Y 0‖ ≤ 1*‖t-0‖ :=
    convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := z.Y) (f' := z.T) (fun s _ => (z.dY s).hasDerivWithinAt)
      (fun s _ => (z.unit s).le) (mem_univ _) (mem_univ _)
  have i := norm_add_le (z.Y t - z.Y 0) (z.Y 0)
  rw [sub_add_cancel] at i
  rw [sub_zero,one_mul,Real.norm_eq_abs] at h
  linarith only [p.point,i,h]

theorem force_bound (t : ℝ) : |z.F t| ≤ 2+|t| := by
  have i := z.F_bound t
  rw [p.unit,norm_one,one_mul] at i
  exact i.trans (p.point_bound t)

theorem stress_bound (t : ℝ) : ‖z.W t‖ ≤ 2+(2+|t|)*|t| := by
  have w := abs_nonneg t
  have h : ‖z.W t - z.W 0‖ ≤ (2+|t|)*‖t-0‖ :=
    (convex_Icc (-|t|) |t|).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := z.W) (f' := fun s => (z.F s:ℂ)*Complex.I*z.T s)
      (fun s _ => (z.W_d s).hasDerivWithinAt)
      (fun s hs => by
        simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,z.unit,mul_one]
        exact (p.force_bound s).trans (add_le_add le_rfl (abs_le.mpr hs)))
      ⟨neg_nonpos.mpr w,w⟩ ⟨neg_abs_le t,le_abs_self _⟩
  have i := norm_add_le (z.W t - z.W 0) (z.W 0)
  rw [sub_add_cancel] at i
  rw [sub_zero,Real.norm_eq_abs] at h
  linarith only [p.stress,i,h]
end Origin

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Origin.point_bound
#print axioms ClosedSimilarity.Limits.Ray.Origin.stress_bound
