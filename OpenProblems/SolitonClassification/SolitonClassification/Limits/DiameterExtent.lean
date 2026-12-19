import SolitonClassification.Limits.Ballistic

/-! # The two zeros bounding a straight component are attained -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

theorem width_test {c r t : ℝ} (p : 0<r) :
    0<γ/3*(r^2-(t-c)^2) ↔ t∈Ioo (c-r) (c+r) := by
  rw [mul_pos_iff_of_pos_left (div_pos γ_pos (by norm_num)),sub_pos,
    sq_lt_sq,abs_of_pos p,abs_lt,mem_Ioo]
  constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]

namespace Trace
variable {Y W : ℝ → ℂ} {s t : ℝ} (a : Trace Y W)
include a


theorem span_exact {r c : ℝ} (h : 0<‖W s‖) (p : 0<r)
    (f : ∀ t ∈ closure (spanAt W s), ‖W t‖=γ/3*(r^2-(t-c)^2)) :
    spanAt W s=Ioo (c-r) (c+r) := by
  have i : spanAt W s ⊆ Ioo (c-r) (c+r) := by
    intro t ht
    rw [←width_test p,←f t (subset_closure ht)]
    exact active ht
  apply Subset.antisymm i
  refine isPreconnected_Ioo.subset_left_of_subset_union
    (a.span_open s) isClosed_closure.isOpen_compl
    (disjoint_compl_right.mono_left subset_closure) ?_ ⟨s,i (start h),start h⟩
  intro t ht
  by_cases k : t ∈ closure (spanAt W s)
  · exact Or.inl (extend_span h k (by rw [f t k];exact (width_test p).mpr ht))
  exact Or.inr k

theorem extent {c : ℝ} (h : 0<‖W s‖)
    (i : ∀ t ∈ spanAt W s, Y t=(↑(γ*(t-c)):ℂ)*axis W s) :
    ∃ r : ℝ, 0<r ∧ spanAt W s=Ioo (c-r) (c+r) ∧
      ∀ t ∈ Icc (c-r) (c+r), Y t=(↑(γ*(t-c)):ℂ)*axis W s ∧
        ‖W t‖=γ/3*(r^2-(t-c)^2) := by
  let r := √(total Y W s)/γ
  have u : 0<total Y W s := by
    unfold total;have := γ_pos;positivity
  have p : 0<r := div_pos (Real.sqrt_pos.mpr u) γ_pos
  have q : γ^2*r^2=total Y W s := by
    rw [←mul_pow,show γ*r=√(total Y W s) from mul_div_cancel₀ _ γ_pos.ne',
      Real.sq_sqrt u.le]
  have j : closure (spanAt W s) ⊆ {t | Y t=(↑(γ*(t-c)):ℂ)*axis W s} :=
    closure_minimal (fun _ ht => i _ ht) (isClosed_eq a.yc (by fun_prop))
  have g : Continuous (total Y W) :=
    (a.yc.norm.pow 2).add (a.wc.norm.const_mul _)
  have k : closure (spanAt W s) ⊆ {t | total Y W t=total Y W s} :=
    closure_minimal (fun _ ht => a.energy h ht) (isClosed_eq g continuous_const)
  have f : ∀ t ∈ closure (spanAt W s), ‖W t‖=γ/3*(r^2-(t-c)^2) := by
    intro t ht
    have b : total Y W t=total Y W s := k ht
    change ‖Y t‖^2+3*γ*‖W t‖=total Y W s at b
    rw [show Y t=(↑(γ*(t-c)):ℂ)*axis W s from j ht,norm_mul,axis_unit h,mul_one,
      Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_pow] at b
    apply mul_left_cancel₀ γ_pos.ne'
    linarith
  have eq := a.span_exact h p f
  have w : closure (spanAt W s)=Icc (c-r) (c+r) := by
    rw [eq,closure_Ioo (by linarith : c-r≠c+r)]
  exact ⟨r,p,eq,fun t ht => ⟨j (w.symm ▸ ht),f t (w.symm ▸ ht)⟩⟩
end Trace

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Trace.span_exact
#print axioms ClosedSimilarity.Limits.Trace.extent
