import Migration.Carrier.Evolution.SpectralSuperposition

/-! # Pointwise multiplication of an integrable time equivalence class by a continuous path -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Evolution
variable {a b : ℝ}

theorem time_product_mem (y : Paths a b) (x : Data a b) :
    MemLp (fun t => y t * x t) 1 (timeMeasure a b) := by
  refine ((Lp.memLp x).const_mul (‖y‖:ℂ)).mono
    (y.continuous.aestronglyMeasurable.mul (Lp.memLp x).1) (ae_of_all _ ?_)
  intro t
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
  exact mul_le_mul_of_nonneg_right (y.norm_coe_le_norm _) (norm_nonneg _)

def timeProduct (y : Paths a b) (x : Data a b) : Data a b :=
  (time_product_mem y x).toLp _

theorem timeProduct_ae (y : Paths a b) (x : Data a b) :
    ⇑(timeProduct y x) =ᵐ[timeMeasure a b] (fun t => y t * x t) :=
  (time_product_mem y x).coeFn_toLp

theorem timeProduct_norm (y : Paths a b) (x : Data a b) :
    ‖timeProduct y x‖ ≤ ‖y‖ * ‖x‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [timeProduct_ae y x] with t h
  rw [h,norm_mul]
  exact mul_le_mul_of_nonneg_right (y.norm_coe_le_norm _) (norm_nonneg _)

end Evolution

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Evolution.timeProduct_ae
#print axioms MigrationGeometry.Carrier.Evolution.timeProduct_norm
