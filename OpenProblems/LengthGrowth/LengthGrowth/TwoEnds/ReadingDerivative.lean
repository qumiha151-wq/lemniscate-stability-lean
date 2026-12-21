import LengthGrowth.TwoEnds.ReadingExpansion

/-! # The two-component Fréchet derivative with the square-root length estimate -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows

open Join Corrector
open Real
open LengthGrowth.Inflections
namespace Closing

variable {a : Profile} {m l R D C : ℝ} {n : ℤ} {k f g : ℝ → ℝ}

theorem quadratic_derivative {X Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (F : X → Z) (B : X →L[ℝ] Z) (C : ℝ)
    (k : ∀ u, ‖F u - F 0 - B u‖ ≤ C * ‖u‖^2) : HasFDerivAt F B 0 := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.IsBigO.trans_isLittleO ?_
    (Asymptotics.isLittleO_norm_pow_id (E' := X) (show 1 < 2 by decide))
  exact Asymptotics.isBigO_iff.mpr ⟨C,Eventually.of_forall fun u => by
    rw [zero_add,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact k u⟩

structure Differential (R D : ℝ) (k : ℝ → ℝ) where
  B : H →L[ℝ] Targets
  bound : ‖B‖ ≤ (1+D)*sqrt R
  formula : ∀ u, B u = value R k u

def broadcast : H →L[ℝ] LowJet :=
  ContinuousLinearMap.pi (fun _ => ContinuousLinearMap.id ℝ H)

theorem differential (hl : 1 ≤ R) (d : 0 ≤ D) (h : Sensor R D C (weight R k)) :
    Nonempty (Differential R D k) := by
  obtain ⟨B,b,p⟩ := gate_observe hl _ h.cont d h.size
  refine ⟨B.comp broadcast,?_,fun u => p (broadcast u)⟩
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  refine (B.le_of_opNorm_le b (broadcast u)).trans ?_
  exact mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg (norm_nonneg u)).mpr
    (fun _ => le_rfl)) (by positivity)

theorem Differential.at_zero (d : Differential R D k) (hl : 1 ≤ R) (hk : Continuous k) :
    read R k 0 = readings R k := by
  have e : rem R k 0 = 0 := norm_le_zero_iff.mp (by simpa using quadratic hl hk 0)
  rw [expand hl hk,← d.formula,map_zero,e,add_zero,add_zero]

theorem Differential.derivative (d : Differential R D k) (hl : 1 ≤ R) (hk : Continuous k) :
    HasFDerivAt (read R k) d.B 0 := by
  apply quadratic_derivative _ _ (R^2)
  intro u
  rw [d.at_zero hl hk,expand hl hk,d.formula]
  rw [add_assoc,add_sub_cancel_left,add_sub_cancel_left]
  exact quadratic hl hk u

end Closing

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Closing.Differential.derivative
#print axioms LengthGrowth.TwoEnds.Closing.differential
