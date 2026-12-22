import Migration.Carrier.Evolution.FullEstimates

/-! # Integration of an actual L¹ class up to a specified time is a bounded linear functional -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Evolution
variable {a b d ν M t : ℝ} {L : ℝ → ℝ → ℂ}

def cumulativeLinear (t : Icc a b) : Data a b →ₗ[ℂ] ℂ where
  toFun f := ∫ x in Iic t, f x ∂timeMeasure a b
  map_add' f g := by
    rw [← integral_add (L1.integrable_coeFn f).integrableOn (L1.integrable_coeFn g).integrableOn]
    exact setIntegral_congr_ae measurableSet_Iic
      ((Lp.coeFn_add f g).mono fun _ e _ => e)
  map_smul' c f := by
    rw [RingHom.id_apply,← integral_smul]
    exact setIntegral_congr_ae measurableSet_Iic
      ((Lp.coeFn_smul c f).mono fun _ e _ => e)

def cumulative (t : Icc a b) : Data a b →L[ℂ] ℂ :=
  (cumulativeLinear t).mkContinuous 1 (fun f => by
    rw [one_mul,L1.norm_eq_integral_norm]
    exact (norm_integral_le_integral_norm _).trans
      (setIntegral_le_integral (L1.integrable_coeFn f).norm
        (Filter.Eventually.of_forall fun _ => norm_nonneg _)))

theorem cumulative_eq (t : Icc a b) (f : Data a b) :
    cumulative t f = ∫ x in Iic t, f x ∂timeMeasure a b := rfl

theorem cumulative_incl {g : ℝ → ℂ} {f : Paths a b}
    (h : ∀ t : Icc a b, f t = g t) (t : Icc a b) :
    cumulative t (incl a b f) = ∫ r in a..(t:ℝ), g r := by
  have z : ⇑(incl a b f) =ᵐ[timeMeasure a b] ⇑f :=
    ContinuousMap.coeFn_toAEEqFun (timeMeasure a b) f
  rw [cumulative_eq,setIntegral_congr_ae measurableSet_Iic (z.mono fun s e _ => e.trans (h s)),
    intervalIntegral.integral_of_le t.property.1,← integral_Icc_eq_integral_Ioc]
  have y : Icc a (t:ℝ) = Icc a b ∩ Iic (t:ℝ) := by
    ext x
    exact ⟨fun e => ⟨⟨e.1,e.2.trans t.property.2⟩,e.2⟩,fun e => ⟨e.1.1,e.2⟩⟩
  rw [y,← setIntegral_indicator measurableSet_Iic,← integral_subtype_comap measurableSet_Icc,
    ← integral_indicator measurableSet_Iic]
  rfl

end Evolution

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Evolution.cumulative_eq
#print axioms MigrationGeometry.Carrier.Evolution.cumulative_incl
