import SolitonClassification.Limits.ReturnMultiplier

/-! # Recover the corrected initial value in coordinates without any choice of argument -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Selected Selected.Response Branch Phased
namespace Profile
variable {p : Profile} (g : p.slow.Chart)
variable {d : ℝ} (b : p.SectionAt d)
include b

theorem initial_value (q : ℝ) : functionAt g q d 0=
    (p.H:ℂ)^2*anchor q (p.H⁻¹,shiftState g d 0) := by
  have e : spin (-(2*origin g d))*spin (2*(viewArc g).ψ (atTime g d 0))=1 := by
    rw [origin,←spin_add,neg_add_cancel,spin_zero]
  have k : (p.H:ℂ)^2*↑(p.H⁻¹^2*gauge q:ℝ)=gauge q := by
    have n := Complex.ofReal_ne_zero.mpr p.Hp.ne'
    push_cast;field_simp
  simp only [functionAt,potential,Arc.argument,Selected.corrected,anchor,
    position_at,height_at,coreRe,coreIm,sample_at g b 0,mul_zero]
  rw [mul_add,mul_left_comm,mul_left_comm (spin _) (↑(gauge q):ℂ),←mul_assoc (spin _),e,one_mul,
    mul_one,mul_add ((p.H:ℂ)^2) _ (↑(p.H⁻¹^2*gauge q:ℝ)),k]

end Profile

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Profile.initial_value
