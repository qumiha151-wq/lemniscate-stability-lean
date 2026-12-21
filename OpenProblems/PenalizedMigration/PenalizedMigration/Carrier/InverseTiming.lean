import PenalizedMigration.Carrier.ElapsedTime

/-! # The physical clock is inverted by the accumulated fourth power of scale -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
open MigrationGeometry.RestartDuhamel
open PhysicalModes AngularReality AngleRecovery Charge
namespace Winding
set_option maxHeartbeats 425000
variable {h : ℝ} {hh : 0 < h}
open Parametric GeometricRate
variable {m : ℝ} {θ : ℝ → ℝ → ℝ} {A : ℝ → ℝ → ℝ → ℝ} {M : ℝ → ℝ → ℝ}

namespace Family
variable (p : Family h m θ A M)
include p

theorem elapsed_joint (r : ℝ) :
    Continuous (fun z : ℝ × Icc (0:ℝ) h =>
      elapsed (scaleR r (A z.1) (M z.1)) z.2) := by
  obtain ⟨W,s,e⟩ := (p.fourth r).primitiveT
  exact ((s.continuous.comp (continuous_fst.prodMk (continuous_const (y:=(0:ℝ))))).eval
    continuous_snd).congr (fun z => e (z.1,0) z.2)

theorem inverse {r : ℝ} (v : 0 < r) {a T : ℝ} {c : ℝ → ℝ}
    (k : ClockPath h T (scaleR r (A a) (M a)) c) {s : ℝ} (u : s ∈ Icc 0 T) :
    elapsed (scaleR r (A a) (M a)) (c s) = s := by
  let f := elapsed (scaleR r (A a) (M a)) ∘ c
  have d : ContinuousOn f (Icc 0 T) :=
    (p.elapsed_cont r a).comp k.cont.continuousOn k.into
  have g (t : ℝ) (i : t ∈ Ioo 0 s) : HasDerivAt f 1 t := by
    have j : t ∈ Ioo 0 T := ⟨i.1,i.2.trans_le u.2⟩
    apply ((p.elapsed_rate r a (k.inside j)).comp t (k.speed t j)).congr_deriv
    rw [← mul_pow,mul_inv_cancel₀ (scale_pos v _ _ _).ne',one_pow]
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le u.1
    (d.mono (Icc_subset_Icc_right u.2)) g (intervalIntegrable_const (c:=(1:ℝ)))
  simpa only [f,Function.comp_apply,k.start,elapsed_zero,sub_zero,
    intervalIntegral.integral_const,smul_eq_mul,mul_one] using e.symm

end Family

end Winding

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Winding.Family.elapsed_joint
#print axioms MigrationGeometry.Carrier.Winding.Family.inverse
