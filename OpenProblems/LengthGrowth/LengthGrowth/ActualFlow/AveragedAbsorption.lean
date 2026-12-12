import LengthGrowth.ActualFlow.AveragedLengthBound

/-! Passage from the coefficients in the scale-integrated first variation
to dissipation of the weighted energy. -/
noncomputable section
open MeasureTheory
namespace LengthGrowth.Averaged

theorem pointwise_absorption {F w b G R ε : ℝ} (he : 0≤ε)
    (main : w^2/2≤b) (cost : |R|≤ε*w*|G|) :
    -b*F^2-R*F ≤ (ε/2-1/2)*(w*F)^2+(ε/2)*G^2 := by
  have control : -(R*F)≤ε*w*|G| * |F| := by
    apply (neg_le_abs _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right cost (abs_nonneg _)
  have young := mul_le_mul_of_nonneg_left (sq_nonneg (w*|F|-|G|)) he
  rw [sub_sq,mul_pow,sq_abs,sq_abs] at young
  linarith only [control,young,mul_le_mul_of_nonneg_right main (sq_nonneg F)]

/-- The maximal function enters only through its ordinary L² bound.
Here w is the square root of the radius weight and R already includes
the power prefactor from the scale integral. -/
theorem entropy_rate {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (F w b G R : α → ℝ) {ε K : ℝ} (he : 0≤ε) (small : ε*(1+K)≤1/2)
    (main : ∀ᵐ x ∂μ, (w x)^2/2≤b x)
    (cost : ∀ᵐ x ∂μ, |R x|≤ε*w x*|G x|)
    (hd : Integrable (fun x => (w x*F x)^2) μ)
    (hg : Integrable (fun x => (G x)^2) μ)
    (hv : Integrable (fun x => -(b x)*(F x)^2-R x*F x) μ)
    (maximal : (∫ x, (G x)^2 ∂μ) ≤ K*∫ x,(w x*F x)^2 ∂μ) :
    (∫ x, -(b x)*(F x)^2-R x*F x ∂μ) ≤ -(∫ x,(w x*F x)^2 ∂μ)/4 := by
  have h := integral_mono_ae hv ((hd.const_mul (ε/2-1/2)).add (hg.const_mul (ε/2)))
    (by
      filter_upwards [main,cost] with x hi hr
      exact pointwise_absorption he hi hr)
  simp only [Pi.add_apply] at h
  rw [integral_add (hd.const_mul _) (hg.const_mul _),integral_const_mul,integral_const_mul] at h
  have hn : 0≤∫ x,(w x*F x)^2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
  linarith only [h,mul_le_mul_of_nonneg_left maximal he,mul_le_mul_of_nonneg_right small hn]

end LengthGrowth.Averaged
#print axioms LengthGrowth.Averaged.entropy_rate
