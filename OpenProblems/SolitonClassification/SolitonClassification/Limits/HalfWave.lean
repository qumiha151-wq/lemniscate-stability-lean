import SolitonClassification.Limits.ArcCorrector

/-! # Half-period symmetry and the complete lattice of inflections -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open BernoulliGeometry

theorem arc_shift_pi (x : ℝ) : arc (x+π)=arc x+cycle/2 := by
  let f (t : ℝ) := arc (t+π)-arc t
  have d (t : ℝ) : HasDerivAt f 0 t := by
    apply (((arc_deriv _).comp t ((hasDerivAt_id' t).add_const π)).sub (arc_deriv t)).congr_deriv
    simp [speed,root,cos_add_pi]
  have u (t : ℝ) := is_const_of_deriv_eq_zero (fun y => (d y).differentiableAt)
    (fun y => (d y).deriv) t 0
  have i := u π
  have e := u x
  simp only [f,zero_add,arc_zero,sub_zero] at e i
  rw [cycle,two_mul]
  linarith

theorem abs_half : Function.Periodic (fun s => |M s|) (cycle/2) := by
  intro t
  have u : angle (t+cycle/2)=angle t+π := by
    rw [←angle_arc (angle t+π),arc_shift_pi,arc_angle]
  simp [M,u,height,root,sin_add_pi,cos_add_pi,neg_div]

theorem arc_multiple (n : ℤ) : arc (n*π)=n*(cycle/2) := by
  let f (x : ℝ) := arc x-x/π*(cycle/2)
  have p : Function.Periodic f π := by
    intro x
    simp only [f,arc_shift_pi,add_div,div_self pi_pos.ne']
    ring
  have m := p.int_mul n 0
  simp only [f,zero_add,arc_zero,zero_div,zero_mul,sub_zero,mul_div_cancel_right₀ _ pi_pos.ne'] at m
  exact sub_eq_zero.mp m

theorem M_zero_iff (s : ℝ) : M s=0 ↔ ∃ n : ℤ, s=n*(cycle/2) := by
  rw [M,height,div_eq_zero_iff,or_iff_left (root_pos _).ne',sin_eq_zero_iff]
  constructor
  · rintro ⟨n,i⟩
    exact ⟨n,by rw [←arc_multiple,i,arc_angle]⟩
  rintro ⟨n,i⟩
  exact ⟨n,by rw [i,←arc_multiple,angle_arc]⟩

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.arc_shift_pi
#print axioms ClosedSimilarity.Limits.M_zero_iff
