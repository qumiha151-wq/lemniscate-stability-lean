import SolitonClassification.Mirror.PhysicalExtrema

/-! # Actual minimum to maximum ratio and geometric normalization -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Mirror
open Reflection SlowStress

namespace Wind
variable {σ : ℝ} {N M d : ℕ} {p : Journey} (h : Wind σ N M d p)
include h

theorem normalized (s : ℝ) :
    Radius.stress h.actual.c s / h.actual.H=normalizedWidth p (p.parameter s) := by
  rw [h.maximum,show Radius.stress h.actual.c s=p.R^2*p.arc.w (p.parameter s)
    from p.stress_eq h.copies h.closes s,normalizedWidth,
    mul_div_mul_left _ _ (sq_pos_of_pos p.Rp).ne']

theorem width (x : ℝ) :
    h.actual.slow.w x=normalizedWidth p (p.parameter (h.actual.arcAt x)) := by
  rw [h.actual.slow_size,h.actual.A_sq,h.normalized]

theorem minimum : h.actual.minimumStress=lower p/upper p := by
  have k : IsLeast (range h.actual.slow.w) (lower p/upper p) := by
    constructor
    · obtain ⟨s,y⟩ := (bottom_value p).1
      refine ⟨(p.clock s-h.actual.o)/h.actual.A,?_⟩
      rw [h.width,Profile.arcAt,mul_div_cancel₀ _ h.actual.Ap.ne',add_sub_cancel,
        Journey.parameter,p.clock.symm_apply_apply,normalizedWidth,y]
    rintro _ ⟨s,rfl⟩
    rw [h.width,normalizedWidth]
    exact div_le_div_of_nonneg_right ((bottom_value p).2 ⟨_,rfl⟩) (upper_pos p).le
  exact k.csInf_eq

theorem scale : p.R/h.actual.A=(√(upper p))⁻¹ := by
  rw [show h.actual.A=√(h.actual.H) from rfl,h.maximum,Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq p.Rp.le]
  exact div_mul_eq_div_div _ _ _ |>.trans (by rw [div_self p.Rp.ne',one_div])

end Wind

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.Wind.minimum
#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.Wind.scale
