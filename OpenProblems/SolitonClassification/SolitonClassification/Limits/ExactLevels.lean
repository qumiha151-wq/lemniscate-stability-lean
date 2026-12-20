import SolitonClassification.Limits.AngleWindow

/-! # Unique zero, unique minimum and exactly two intersections on the split interval -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

theorem exactly_two {d : ℝ} (i : d∈Ioo bottom edge) :
    ∃ x y, x≠y ∧ 0<deriv angle x ∧ deriv angle y<0 ∧
      ∀ t, (t∈Ioo (0:ℝ) 1 ∧ angle t=d) ↔ t=x ∨ t=y := by
  obtain ⟨x,y,l,m,n,f,g,a,b⟩ := two_levels i
  refine ⟨x,y,n,a,b,fun t => ⟨?_,?_⟩⟩
  · rintro ⟨h,j⟩
    by_cases u : t=x
    · exact Or.inl u
    right
    apply ellipse_injective h m
    have z := same_level l h (f.trans j.symm) (Ne.symm u)
    have w := same_level l m (f.trans g.symm) n
    linarith only [mul_left_cancel₀ slope_pos.ne' (z.trans w.symm)]
  rintro (rfl|rfl)
  · exact ⟨l,f⟩
  exact ⟨m,g⟩

theorem zero_iff {t : ℝ} (i : t∈Ioo (0:ℝ) 1) : angle t=0 ↔ t=target := by
  have v : 0≤ellipseVariable t := by unfold ellipseVariable;positivity
  rw [angle,mul_eq_zero,or_iff_right (mul_ne_zero K_pos.ne' (by positivity))]
  exact ⟨fun j => selected.unique ⟨i,j⟩ ⟨target_bounds,target_eq⟩,fun e => e.symm ▸ target_eq⟩

theorem angle_square (t : ℝ) : 4*slope*(angle t-bottom)=K*tilt t^2 := by
  have := slope_pos
  rw [mul_sub,bottom,mul_div_cancel₀ _ (show 4*slope≠0 by positivity),angle,tilt,Q]
  ring

theorem minimum : ∃! t, t∈Ioo (0:ℝ) 1 ∧ angle t=bottom := by
  have a := slope_pos
  have j : 0<(offset-slope)/(2*slope) :=
    div_pos (sub_pos.mpr gap) (by positivity)
  have e (t : ℝ) : angle t=bottom ↔ ellipseVariable t=(offset-slope)/(2*slope) := by
    have v := angle_square t
    rw [eq_div_iff (by positivity)]
    constructor
    · intro h
      rw [h,sub_self,mul_zero,eq_comm,mul_eq_zero,or_iff_right K_pos.ne',sq_eq_zero_iff,tilt] at v
      linarith only [v]
    intro h
    rw [show tilt t=0 by rw [tilt];linarith only [h],sq,zero_mul,mul_zero] at v
    exact sub_eq_zero.mp ((mul_eq_zero.mp v).resolve_left (by positivity))
  simp_rw [e]
  exact ellipse_surjective j

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.exactly_two
#print axioms ClosedSimilarity.Limits.Selected.zero_iff
#print axioms ClosedSimilarity.Limits.Selected.minimum
