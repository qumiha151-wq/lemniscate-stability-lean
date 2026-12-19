import SolitonClassification.Limits.DiameterExtent

/-! # Every positive-stress component in the degenerate case is a diameter -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

def Diameter (Y W : ℝ → ℂ) (s : ℝ) : Prop :=
  ∃ c r : ℝ, 0<r ∧ spanAt W s=Ioo (c-r) (c+r) ∧
    ∀ t ∈ Icc (c-r) (c+r),
      Y t=(↑(γ*(t-c)):ℂ)*axis W s ∧
      W t=((γ/3*(r^2-(t-c)^2):ℝ):ℂ)*axis W s

def Straight (Y W : ℝ → ℂ) : Prop :=
  Y 0=0 ∧
  (∀ s, 0<‖W s‖ → Diameter Y W s) ∧
  spanAt W 0=Ioo (-(1/omega0)) (1/omega0) ∧
  ∀ t ∈ Icc (-(1/omega0)) (1/omega0),
    Y t=(↑(γ*t):ℂ)*W 0 ∧ W t=((1-(omega0*t)^2:ℝ):ℂ)*W 0

namespace Trace
variable {Y W : ℝ → ℂ} {s t : ℝ} (a : Trace Y W)
include a


theorem diameter (e : Y 0=0) (h : 0<‖W s‖) : Diameter Y W s := by
  obtain ⟨c,i⟩ := a.scalar_origin e h
  obtain ⟨r,p,g,k⟩ := a.extent h i
  have b : closure (spanAt W s) ⊆ {t | W t=(‖W t‖:ℂ)*axis W s} := by
    refine closure_minimal ?_ (isClosed_eq a.wc
      ((Complex.continuous_ofReal.comp a.wc.norm).mul continuous_const))
    intro t j
    change W t=_
    rw [←a.flat_axis e h j,axis,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (active j).ne')]
  rw [g,closure_Ioo (by linarith : c-r≠c+r)] at b
  exact ⟨c,r,p,g,fun t ht => ⟨(k t ht).1,by rw [←(k t ht).2];exact b ht⟩⟩

theorem straight (e : Y 0=0) : Straight Y W := by
  have h := a.peak_pos
  have b : axis W 0=W 0 := by rw [axis,a.peak,Complex.ofReal_one,div_one]
  obtain ⟨c,r,p,g,f⟩ := a.diameter e h
  have z := f 0 (Ioo_subset_Icc_self (g ▸ start h))
  have j : axis W 0≠0 := by rw [←norm_pos_iff,axis_unit h];norm_num
  have u := (mul_eq_zero.mp (z.1.symm.trans e)).resolve_right j
  have v : c=0 := by
    rw [Complex.ofReal_eq_zero,mul_eq_zero] at u
    linarith [u.resolve_left γ_pos.ne']
  subst c
  simp only [zero_sub,zero_add,sub_zero,b] at g f z
  have i : γ/3*r^2=1 := by
    have l : ((γ/3*r^2:ℝ):ℂ)=1 := mul_right_cancel₀ (norm_pos_iff.mp h)
      (by simpa using z.2.symm)
    exact_mod_cast l
  have q : omega0*r=1 := by
    have m : (omega0*r)^2=1 := by rw [mul_pow];rw [←freq] at i;linarith
    nlinarith [mul_pos omega0_pos p]
  have d : r=1/omega0 := (eq_div_iff omega0_pos.ne').mpr (by rw [mul_comm,q])
  refine ⟨e,fun _ w => a.diameter e w,by rw [←d,g],?_⟩
  rw [←d]
  intro t ht
  refine ⟨(f t ht).1,?_⟩
  rw [(f t ht).2,show γ/3*(r^2-t^2)=1-(omega0*t)^2 by
    rw [mul_sub,i,←freq];ring]
end Trace

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Trace.diameter
#print axioms ClosedSimilarity.Limits.Trace.straight
