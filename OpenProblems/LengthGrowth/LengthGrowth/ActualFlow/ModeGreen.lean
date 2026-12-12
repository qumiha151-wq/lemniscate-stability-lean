import LengthGrowth.ActualFlow.PassOutcome

/-! Spatial sine modes for the mixed fourth-order boundary conditions.
Only the third derivative needs an almost-everywhere integration by
parts. Lower derivatives are continuous, including at the endpoints. -/

noncomputable section
open MeasureTheory Set Filter
namespace LengthGrowth.RotatingFront.Rows.Join

variable {f g : ℝ → ℝ} {J : Fin 5 → ℝ → ℝ} {ξ : ℝ}

private theorem mode_regular (hf : Continuous f) (hg : Continuous g)
    (hd : ∀ z ∈ Ioo (0:ℝ) 1, HasDerivAt f (g z) z) :
    AbsolutelyContinuousOnInterval f 0 1 ∧
      ∀ᵐ z ∂endMeasure 1, HasDerivAt f (g z) z := by
  constructor
  · have he (z : ℝ) (hz : z ∈ uIcc (0:ℝ) 1) :
        f z = (∫ y in (0:ℝ)..z, g y) + f 0 := by
      rw [uIcc_of_le zero_le_one] at hz
      rw [← sub_eq_iff_eq_add]
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hz.1 hf.continuousOn
        (fun y hy => hd y ⟨hy.1,hy.2.trans_le hz.2⟩) (hg.intervalIntegrable 0 z)).symm
    have ha := (hg.intervalIntegrable (0:ℝ) 1 (μ := volume)).absolutelyContinuousOnInterval_intervalIntegral
      left_mem_uIcc
    rw [absolutelyContinuousOnInterval_iff] at ha ⊢
    intro ε hε
    obtain ⟨δ,hδ,h⟩ := ha ε hε
    refine ⟨δ,hδ,fun E hE hd => lt_of_eq_of_lt ?_ (h E hE hd)⟩
    apply Finset.sum_congr rfl
    intro i hi
    obtain ⟨hx,hy⟩ := hE.1 i hi
    rw [he _ hx,he _ hy,dist_add_right]
  · unfold endMeasure
    rw [← restrict_Ioo_eq_restrict_Ioc]
    exact (ae_restrict_mem measurableSet_Ioo).mono hd

private theorem mode_shift {φ ψ : ℝ → ℝ} {c : ℝ}
    (hf : AbsolutelyContinuousOnInterval f 0 1)
    (hd : ∀ᵐ z ∂endMeasure 1, HasDerivAt f (g z) z)
    (hψ : Continuous ψ) (hφ : ∀ z, HasDerivAt φ (c*ψ z) z)
    (h₀ : φ 0 * f 0 = 0) (h₁ : φ 1 * f 1 = 0) :
    (∫ z in Ioc (0:ℝ) 1, g z * φ z) = -c * (∫ z in Ioc (0:ℝ) 1, f z * ψ z) := by
  have eq : deriv φ = fun z => c * ψ z := funext fun z => (hφ z).deriv
  have hc : ContDiff ℝ 1 φ := by
    refine contDiff_one_iff_deriv.mpr ⟨fun z => (hφ z).differentiableAt,?_⟩
    rw [eq]
    exact continuous_const.mul hψ
  have ha : AbsolutelyContinuousOnInterval φ 0 1 := hc.contDiffOn.absolutelyContinuousOnInterval
  have hi := ha.integral_mul_deriv_eq_deriv_mul hf
  rw [intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le zero_le_one,
    h₁,h₀,sub_zero,zero_sub,eq] at hi
  calc
    _ = ∫ z in Ioc (0:ℝ) 1, φ z * deriv f z := by
      apply integral_congr_ae
      filter_upwards [hd] with z hz
      rw [hz.deriv,mul_comm]
    _ = _ := by
      rw [hi,neg_mul,← integral_const_mul]
      congr 1
      apply integral_congr_ae
      exact Eventually.of_forall fun z => by ring

private theorem mode_cos (hf : Continuous f) (hg : Continuous g)
    (hd : ∀ z, HasDerivAt f (g z) z) (h₀ : f 0 = 0) (hc : Real.cos ξ = 0) :
    (∫ z in Ioc (0:ℝ) 1, g z * Real.cos (ξ*z)) =
      ξ * (∫ z in Ioc (0:ℝ) 1, f z * Real.sin (ξ*z)) := by
  obtain ⟨ha,he⟩ := mode_regular hf hg (fun z _ => hd z)
  have ht (z : ℝ) : HasDerivAt (fun y => Real.cos (ξ*y)) (-ξ * Real.sin (ξ*z)) z := by
    apply ((hasDerivAt_id' z).const_mul ξ).cos.congr_deriv
    ring
  simpa only [neg_neg] using
    mode_shift ha he (ψ := fun z => Real.sin (ξ*z)) (by fun_prop) ht
      (by simp [h₀]) (by simp [hc])

private theorem mode_sin (hf : AbsolutelyContinuousOnInterval f 0 1)
    (hd : ∀ᵐ z ∂endMeasure 1, HasDerivAt f (g z) z) (h₁ : f 1 = 0) (ξ : ℝ) :
    (∫ z in Ioc (0:ℝ) 1, g z * Real.sin (ξ*z)) =
      -ξ * (∫ z in Ioc (0:ℝ) 1, f z * Real.cos (ξ*z)) := by
  have ht (z : ℝ) : HasDerivAt (fun y => Real.sin (ξ*y)) (ξ * Real.cos (ξ*z)) z := by
    apply ((hasDerivAt_id' z).const_mul ξ).sin.congr_deriv
    ring
  exact mode_shift hf hd (ψ := fun z => Real.cos (ξ*z)) (by fun_prop) ht
    (by simp) (by simp [h₁])

theorem ReadSlice.mode_one (h : ReadSlice 1 J) (hc : Real.cos ξ = 0) :
    (∫ z in Ioc (0:ℝ) 1, J 1 z * Real.cos (ξ*z)) =
      ξ * (∫ z in Ioc (0:ℝ) 1, J 0 z * Real.sin (ξ*z)) :=
  mode_cos h.c₀ h.c₁ h.d₀ h.boundary.1 hc

theorem ReadSlice.mode_two (h : ReadSlice 1 J) (hc : Real.cos ξ = 0) :
    (∫ z in Ioc (0:ℝ) 1, J 2 z * Real.sin (ξ*z)) =
      -(ξ^2) * (∫ z in Ioc (0:ℝ) 1, J 0 z * Real.sin (ξ*z)) := by
  obtain ⟨ha,he⟩ := mode_regular h.c₁ h.c₂ h.d₁
  rw [mode_sin ha he h.boundary.2.2.1 ξ,h.mode_one hc]
  ring

theorem ReadSlice.mode_three (h : ReadSlice 1 J) (hc : Real.cos ξ = 0) :
    (∫ z in Ioc (0:ℝ) 1, J 3 z * Real.cos (ξ*z)) =
      -(ξ^3) * (∫ z in Ioc (0:ℝ) 1, J 0 z * Real.sin (ξ*z)) := by
  rw [mode_cos h.c₂ h.c₃ h.d₂ h.boundary.2.1 hc,h.mode_two hc]
  ring

theorem ReadSlice.mode_four (h : ReadSlice 1 J) (hc : Real.cos ξ = 0) :
    (∫ z in Ioc (0:ℝ) 1, J 4 z * Real.sin (ξ*z)) =
      ξ^4 * (∫ z in Ioc (0:ℝ) 1, J 0 z * Real.sin (ξ*z)) := by
  rw [mode_sin h.ac h.d₃ h.boundary.2.2.2 ξ,h.mode_three hc]
  ring

theorem UnitFlow.mode_four {R ω : ℝ} {l : ℝ → ℝ} {W : ℝ → Fin 5 → ℝ → ℝ}
    {Q : ℝ → ℝ → ℝ} (h : UnitFlow R ω l W Q) :
    ∀ᵐ t ∂half, ∀ ξ : ℝ, Real.cos ξ = 0 →
      (∫ z in Ioc (0:ℝ) 1, W t 4 z * Real.sin (ξ*z)) =
        ξ^4 * (∫ z in Ioc (0:ℝ) 1, W t 0 z * Real.sin (ξ*z)) := by
  filter_upwards [h.weak.space] with t ht
  rw [show lengthAt 1 0 t = 1 by simp [lengthAt]] at ht
  exact fun _ hc => ht.mode_four hc

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.ReadSlice.mode_one
#print axioms LengthGrowth.RotatingFront.Rows.Join.ReadSlice.mode_two
#print axioms LengthGrowth.RotatingFront.Rows.Join.ReadSlice.mode_three
#print axioms LengthGrowth.RotatingFront.Rows.Join.ReadSlice.mode_four
#print axioms LengthGrowth.RotatingFront.Rows.Join.UnitFlow.mode_four
