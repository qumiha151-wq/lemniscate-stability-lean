import Migration.Carrier.Evolution.FourthGain

/-! # Continuous paths on a closed interval and their dense map into the actual L¹ space -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Evolution
variable {a b d ν M t : ℝ} {L : ℝ → ℝ → ℂ}

def timeMeasure (a b : ℝ) : Measure (Icc a b) :=
  Measure.comap (Subtype.val : Icc a b → ℝ) volume

instance timeFinite (a b : ℝ) : IsFiniteMeasure (timeMeasure a b) := by
  constructor
  rw [timeMeasure,(MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply,
    Set.image_univ,Subtype.range_coe,Real.volume_Icc]
  exact ENNReal.ofReal_lt_top

abbrev Paths (a b : ℝ) := C(Icc a b,ℂ)
abbrev Data (a b : ℝ) := Lp ℂ 1 (timeMeasure a b)
def incl (a b : ℝ) : Paths a b →L[ℂ] Data a b :=
  ContinuousMap.toLp 1 (timeMeasure a b) ℂ

theorem incl_dense (a b : ℝ) : DenseRange (incl a b) :=
  ContinuousMap.toLp_denseRange ℂ (timeMeasure a b) ℂ (by simp)

def liftPath (l : a ≤ b) (f : Paths a b) (t : ℝ) := f (projIcc a b l t)

theorem liftPath_cont (l : a ≤ b) (f : Paths a b) : Continuous (liftPath l f) :=
  f.continuous.comp continuous_projIcc

theorem liftPath_eq (l : a ≤ b) (f : Paths a b) (t : Icc a b) :
    liftPath l f t = f t := by rw [liftPath,projIcc_of_mem l t.property]

theorem liftPath_le (l : a ≤ b) (f : Paths a b) (t : ℝ) : ‖liftPath l f t‖ ≤ ‖f‖ :=
  f.norm_coe_le_norm _

end Evolution

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Evolution.incl_dense
#print axioms MigrationGeometry.Carrier.Evolution.liftPath_cont
#print axioms MigrationGeometry.Carrier.Evolution.liftPath_eq
