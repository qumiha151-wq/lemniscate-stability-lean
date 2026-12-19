import SolitonClassification.Limits.Collinear

/-! # Exact energy and affine displacement on a straight piece -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

def total (Y W : ℝ → ℂ) (x : ℝ) := ‖Y x‖^2+3*γ*‖W x‖

theorem total_eq (Y W : ℝ → ℂ) (x : ℝ) :
    total Y W x=‖Y x‖^2+‖companion W x‖^2 := by
  rw [total,companion_norm,mul_pow,radius_sq,←freq]
  ring

namespace Trace
variable {Y W : ℝ → ℂ} {s t : ℝ} (a : Trace Y W)
include a


theorem energy (h : 0<‖W s‖) (j : t∈spanAt W s) : total Y W t=total Y W s := by
  rw [total_eq,total_eq]
  refine zero_derivative (f:=fun x => ‖Y x‖^2+‖companion W x‖^2)
    (span_convex W s) (start h) j ?_
  intro x i
  apply ((a.first (active i)).norm_sq.add (a.second (active i)).norm_sq).congr_deriv
  rw [←Complex.ofReal_neg,←Complex.real_smul,←Complex.real_smul,
    real_inner_smul_right,real_inner_smul_right,real_inner_comm (Y x)]
  ring

theorem flat_axis (e : Y 0=0) (h : 0<‖W s‖) (j : t∈spanAt W s) :
    axis W t=axis W s :=
  zero_derivative (span_convex W s) (start h) j fun _ i => a.axis_d e (active i)

theorem affine (e : Y 0=0) (h : 0<‖W s‖) (j : t∈spanAt W s) :
    Y t=Y s+(↑(t-s):ℂ)*(axis W s*γ) := by
  let f (x : ℝ) := Y x-(↑(x-s):ℂ)*(axis W s*γ)
  have k : f t=f s := by
    apply zero_derivative (span_convex W s) (start h) j
    intro x i
    apply ((a.velocity (active i)).sub
      (((hasDerivAt_id' x).sub_const s).ofReal_comp.mul_const (axis W s*γ))).congr_deriv
    rw [a.flat_axis e h i,Complex.ofReal_one,one_mul,sub_self]
  dsimp only [f] at k
  rw [sub_self,Complex.ofReal_zero,zero_mul,sub_zero] at k
  exact sub_eq_iff_eq_add.mp k

theorem scalar_origin (e : Y 0=0) (h : 0<‖W s‖) :
    ∃ c : ℝ, ∀ t ∈ spanAt W s, Y t=(↑(γ*(t-c)):ℂ)*axis W s := by
  obtain ⟨r,i⟩ := a.aligns e h
  let u := r*(3*omega0*radius W s)
  have w : Y s=(u:ℂ)*axis W s := by
    rw [i,axis_formula h,←mul_assoc,←Complex.ofReal_mul]
  refine ⟨s-u/γ,fun t j => ?_⟩
  rw [a.affine e h j,w,show γ*(t-(s-u/γ))=u+(t-s)*γ by rw [mul_sub,mul_sub,mul_div_cancel₀ _ γ_pos.ne'];ring]
  push_cast
  ring
end Trace

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Trace.energy
#print axioms ClosedSimilarity.Limits.Trace.affine
#print axioms ClosedSimilarity.Limits.Trace.scalar_origin
