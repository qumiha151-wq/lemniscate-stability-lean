import PenalizedMigration.ChargeMotion

/-! # A constant winding contribution to the first derivative of a lifted angle -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
open MigrationGeometry.RestartDuhamel
open PhysicalModes AngularReality AngleRecovery Charge
namespace Winding
set_option maxHeartbeats 1700000
variable {h : ℝ} {hh : 0 < h} {m : ℝ} {z w : State h} {d : Launch}

/-- For a lift θ(x) = m x + f(x) with periodic f, the first derivative has
one extra constant mode. No new high frequencies are introduced. -/
def bias (h m : ℝ) : Spectrum h := heat h (m • unitData)

theorem bias_mode (m : ℝ) (n : ℤ) (t : Icc (0:ℝ) h) : bias h m n t = m • unitData n := by
  change (Real.exp (-t.val * (n:ℝ)^4):ℂ) * (m • unitData n) = _
  by_cases e : n = 0
  · simp [e]
  simp [unit_off e]

theorem bias_field (m : ℝ) (t : Icc (0:ℝ) h) (s : ℝ) :
    Field.field (bias h m) t s = (m:ℂ) := by
  rw [Field.field,tsum_eq_single (0:ℤ)]
  · rw [Field.term,bias_mode,unit_at]
    simp [Field.wave,Complex.real_smul]
  intro n u
  rw [Field.term,bias_mode,unit_off u,smul_zero,zero_mul]

theorem bias_law (m : ℝ) (h : ℝ) : Law (fun _ : State h => bias h m) := by
  refine ⟨contDiff_const,fun _ _ _ _ _ => rfl,?_,?_⟩
  · intro _
    rw [bias,reflect_heat]
    have s : reflectData 0 = 0 := by
      apply Subtype.ext
      funext n
      change conj (0:ℂ) = 0
      exact map_zero _
    exact congrArg (heat h) (congrArg Prod.snd (start_real 0 s m))
  intro a _
  rw [bias,shift_heat]
  exact congrArg (heat h) (congrArg Prod.snd (start_shift 0 m a))

end Winding

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Winding.bias_field
#print axioms MigrationGeometry.Carrier.Winding.bias_law
