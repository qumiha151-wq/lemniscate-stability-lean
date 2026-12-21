import LengthGrowth.TwoEnds.SignedVelocity

/-! # A variable endpoint primitive on the low spatial rows -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows
open Join Quarter Cut Closing
open Real
open LengthGrowth.Inflections
namespace Motion

variable {a : Profile} {R m l w A B C η s t : ℝ} {n : ℤ}
variable {u v : ℝ → ℝ} {d : LowJet}

variable {L : ℝ → ℝ}

def integrand (a : Profile) (A : ℝ) (d : LowJet) (x : ℝ) :=
  (Cut.coeff a bulk A x : ℂ) * d 0 x

theorem integrand_bound (h : Matching.Front a) : Acts level (integrand a) :=
  (bulk_size h (F := bulk) (by unfold bulk; fun_prop)).1.on_level (entry 0)

theorem integral_row (c : Continuous L) (b : ∀ t, 1 ≤ L t)
    (U : Action L B (integrand a)) :
    ∃ T : ℝ → LowJet →L[ℂ] ℂ, (∀ d, Continuous (fun t => T t d)) ∧
      (∀ t, ‖T t‖ ≤ sqrt (L t)*B) ∧
      ∀ t d, T t d = primitivePart (truncated a (L t)) d (L t) := by
  refine ⟨fun t => (primRow (L t)).comp (U.T t),?_,?_,?_⟩
  · intro d
    exact (primRow_cont.comp c).clm_apply (U.path d)
  · intro t
    exact ((primRow (L t)).opNorm_comp_le _).trans
      (mul_le_mul (primRow_norm (zero_le_one.trans (b t))) (U.bound t)
        (norm_nonneg _) (sqrt_nonneg _))
  intro t d
  have r := zero_le_one.trans (b t)
  rw [ContinuousLinearMap.comp_apply,primRow_apply _ r,prim,primitivePart]
  apply intervalIntegral.integral_congr_ae_restrict
  rw [uIoc_of_le r,← Measure.restrict_congr_set (Ioo_ae_eq_Ioc (a := 0) (b := L t))]
  have sub : volume.restrict (Ioo 0 (L t)) ≤ half := Measure.restrict_mono (fun _ h => h.1) le_rfl
  filter_upwards [ae_mono sub (U.formula t d),ae_restrict_mem measurableSet_Ioo] with x e hx
  exact e hx.2

end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.integrand_bound
#print axioms LengthGrowth.TwoEnds.Motion.integral_row
