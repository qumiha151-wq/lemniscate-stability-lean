import SolitonClassification.Limits.HarmonicFormula

/-! # Angular momentum at the boundary of a nonzero component -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

def area (Y W : ℝ → ℂ) (t : ℝ) :=
  Y t*conj (companion W t)-companion W t*conj (Y t)

theorem companion_zero {W : ℝ → ℂ} {t : ℝ} (h : W t=0) :
    companion W t=0 := by rw [companion,momentum,h,zero_div,mul_zero]

theorem axis_formula {W : ℝ → ℂ} {t : ℝ} (h : 0<‖W t‖) :
    companion W t=(↑(3*omega0*radius W t):ℂ)*axis W t := by
  have e : (radius W t:ℂ)^2=‖W t‖ := by exact_mod_cast radius_sq W t
  rw [companion,momentum,axis,←e]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr (radius_pos h).ne']

namespace Trace
variable {Y W : ℝ → ℂ} {s t : ℝ} (a : Trace Y W)
include a


theorem companion_c : Continuous (companion W) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  by_cases h : W t=0
  · rw [ContinuousAt,companion_zero h,tendsto_zero_iff_norm_tendsto_zero]
    have i := (a.wc.norm.sqrt.continuousAt (x:=t)).tendsto.const_mul (3*omega0)
    simp only [h,norm_zero,Real.sqrt_zero,mul_zero] at i
    simp only [companion_norm,radius]
    exact i
  exact (a.second (norm_pos_iff.mpr h)).continuousAt

theorem area_c : Continuous (area Y W) :=
  (a.yc.mul (Complex.continuous_conj.comp a.companion_c)).sub
    (a.companion_c.mul (Complex.continuous_conj.comp a.yc))

theorem conservation (h : 0<‖W s‖) (j : t∈spanAt W s) :
    area Y W t=area Y W s := by
  obtain ⟨u,v⟩ := a.formula h j
  have i : (sin (angleFrom W s t):ℂ)^2+(cos (angleFrom W s t):ℂ)^2=1 := by
    exact_mod_cast sin_sq_add_cos_sq _
  simp only [area,u,v,map_add,map_sub,map_mul,Complex.conj_ofReal]
  linear_combination (Y s*conj (companion W s)-companion W s*conj (Y s))*i

theorem whole (h : 0<‖W s‖) (k : area Y W s≠0) : spanAt W s=univ := by
  have j : closure (spanAt W s) ⊆ {t | area Y W t=area Y W s} :=
    closure_minimal (fun _ b => a.conservation h b)
      (isClosed_eq a.area_c continuous_const)
  have i : closure (spanAt W s) ⊆ spanAt W s := by
    intro t ht
    refine extend_span h ht (norm_pos_iff.mpr ?_)
    intro w
    apply k
    rw [←(show area Y W t=area Y W s from j ht),area,companion_zero w,
      map_zero,mul_zero,zero_mul,sub_zero]
  exact IsClopen.eq_univ ⟨isClosed_of_closure_subset i,a.span_open s⟩ ⟨s,start h⟩
end Trace

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Trace.conservation
#print axioms ClosedSimilarity.Limits.Trace.whole
