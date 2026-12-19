import SolitonClassification.Limits.Ellipse

/-! # Collinearity on every component of a degenerate trace -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

theorem collinear {u v : ℂ} (h : u*conj v-v*conj u=0) (j : v≠0) :
    ∃ r : ℝ, u=(r:ℂ)*v := by
  have i : conj (u/v)=u/v := by
    rw [map_div₀,div_eq_div_iff (by simpa using j) j,mul_comm (conj u)]
    exact (sub_eq_zero.mp h).symm
  obtain ⟨r,w⟩ := Complex.conj_eq_iff_real.mp i
  exact ⟨r,(div_eq_iff j).mp w⟩

theorem direction_flat {f : ℝ → ℂ} {x r : ℝ} (h : 0<‖f x‖)
    (d : HasDerivAt f ((r:ℂ)*f x) x) :
    HasDerivAt (fun t => f t/‖f t‖) 0 x := by
  have i := d.norm_sq.sqrt (sq_pos_of_pos h).ne'
  simp only [Real.sqrt_sq (norm_nonneg _),←Complex.real_smul,real_inner_smul_right,
    real_inner_self_eq_norm_sq] at i
  have j : HasDerivAt (fun t => ‖f t‖) (r*‖f x‖) x := by
    apply i.congr_deriv
    field_simp
  apply (d.div j.ofReal_comp (Complex.ofReal_ne_zero.mpr h.ne')).congr_deriv
  rw [Complex.ofReal_mul]
  ring

namespace Trace
variable {Y W : ℝ → ℂ} {s t : ℝ} (a : Trace Y W)
include a


theorem degenerate_area (e : Y 0=0) (h : 0<‖W s‖) : area Y W s=0 := by
  by_contra k
  have i : (0:ℝ)∈spanAt W s := by rw [a.whole h k];trivial
  apply k
  rw [←a.conservation h i,area,e,map_zero,zero_mul,mul_zero,sub_zero]

theorem aligns (e : Y 0=0) (h : 0<‖W s‖) :
    ∃ r : ℝ, Y s=(r:ℂ)*companion W s := by
  apply collinear (a.degenerate_area e h)
  rw [←norm_pos_iff,companion_norm]
  exact mul_pos (mul_pos (by norm_num) omega0_pos) (radius_pos h)

theorem axis_d (e : Y 0=0) (h : 0<‖W s‖) : HasDerivAt (axis W) 0 s := by
  obtain ⟨r,i⟩ := a.aligns e h
  have k : HasDerivAt (companion W) ((↑(-angular W s*r):ℂ)*companion W s) s := by
    apply (a.second h).congr_deriv
    rw [i,Complex.ofReal_mul,Complex.ofReal_neg,mul_assoc]
  have w : 0<‖companion W s‖ := by
    rw [companion_norm]
    exact mul_pos (mul_pos (by norm_num) omega0_pos) (radius_pos h)
  apply (direction_flat w k).congr_of_eventuallyEq
  filter_upwards [a.wc.norm.continuousAt.eventually (lt_mem_nhds h)] with t ht
  have p : 0<3*omega0*radius W t :=
    mul_pos (mul_pos (by norm_num) omega0_pos) (radius_pos ht)
  rw [companion_norm,axis_formula ht,
    mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr p.ne')]
end Trace

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Trace.axis_d
