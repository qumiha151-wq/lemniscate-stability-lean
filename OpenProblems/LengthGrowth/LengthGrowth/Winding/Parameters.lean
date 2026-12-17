import LengthGrowth.Winding.Copies

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Winding
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

open Complex MeasureTheory
variable {X Y : ℝ → ℂ} {f : ℂ → ℝ}

/-- Change of labels from a coordinate of constant speed. -/
structure Change (u : ℝ → ℝ) : Prop where
  continuous : Continuous (deriv u)
  smooth : ∀ x, HasDerivAt u (deriv u x) x
  endpoints : u 4 = u 0 + 4

variable {u : ℝ → ℝ} {r v : ℝ}

theorem Change.reaches (c : Change u) (p : Function.Periodic Y 4) (x : ℝ) :
    ∃ z : ℝ, Y (u z) = Y x := by
  obtain ⟨y,hy,he⟩ := p.exists_mem_Ico (by norm_num) x (u 0)
  have hc : Continuous u := continuous_iff_continuousAt.mpr fun z => (c.smooth z).continuousAt
  have h₄ : y ∈ Icc (u 0) (u 4) := by rw [c.endpoints]; exact Ico_subset_Icc_self hy
  obtain ⟨z,_,hz⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 4) hc.continuousOn h₄
  exact ⟨z,by rw [hz,he]⟩

theorem Copies.label_image (a : Copies X Y) (c : Change u) (hr : 0 < r) :
    ImageData r X (fun x => (r:ℂ) * Y (u x)) := by
  refine ⟨hr,fun x => ?_,fun z hz => ?_⟩
  · obtain ⟨z,hz,e⟩ := a.radius (u x)
    exact ⟨z,hz,by rw [norm_mul,e,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]⟩
  · obtain ⟨⟨x,ex⟩,⟨y,ey⟩⟩ := a.contains hz
    obtain ⟨j,hj⟩ := c.reaches a.periodic x
    obtain ⟨l,hl⟩ := c.reaches a.periodic y
    exact ⟨⟨j,by simp only [hj,ex]⟩,⟨l,by simp only [hl,ey,mul_neg]⟩⟩

theorem Change.integral (c : Change u) :
    (∫ x in (0:ℝ)..4, v*deriv u x) = v*4 := by
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => c.smooth x)
      (c.continuous.intervalIntegrable 0 4),c.endpoints,add_sub_cancel_left]

theorem Copies.label_mean (a : Copies X Y) (c : Change u) (hr : 0 < r)
    (hv : 0 < v) (hf : Test f) :
    mean r (fun x => (r:ℂ) * Y (u x)) (fun x => v*deriv u x) f =
    ∫ z in (0:ℝ)..1, reflect f (X z) := by
  have hp : Function.Periodic (fun z => f (Y z)) 4 := a.periodic.comp f
  have hc : Continuous (fun z => f (Y z)) := hf.cont.comp a.full
  have he := intervalIntegral.integral_comp_mul_deriv (a := (0:ℝ)) (b := 4)
    (fun x _ => c.smooth x) c.continuous.continuousOn hc
  rw [c.endpoints,hp.intervalIntegral_add_eq (u 0) 0,zero_add] at he
  have h₀ : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have h₁ (x : ℝ) : v*deriv u x * f ((r:ℂ) * Y (u x) / (r:ℂ)) =
      v * (((fun z => f (Y z)) ∘ u) x * deriv u x) := by
    rw [mul_div_cancel_left₀ _ h₀]
    simp only [Function.comp_apply]
    ring
  unfold mean
  simp_rw [h₁]
  rw [intervalIntegral.integral_const_mul v,he,c.integral,← a.four hf]
  field_simp

end LengthGrowth.Winding
#print axioms LengthGrowth.Winding.Change.reaches
#print axioms LengthGrowth.Winding.Copies.label_image
#print axioms LengthGrowth.Winding.Change.integral
#print axioms LengthGrowth.Winding.Copies.label_mean
