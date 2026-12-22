import Migration.Carrier.Evolution.TimeTriangle

/-! # Continuity and parameter differentiation of the cell Fourier integral -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Evolution
open Frequency
variable {n : ℤ} {f g : ℝ × ℝ → ℂ}

theorem cf_continuous {P : Type*} [MetricSpace P] [ProperSpace P] {F : P × ℝ → ℂ}
    (h : Continuous F) (n : ℤ) :
    Continuous (fun x => cf 0 (slice F x) n) := by
  have c : Continuous (fun z : P × ℝ => conj (Frequency.mode 0 n z.2)*F z) :=
    ((mode_cont 0 n).comp continuous_snd).star.mul h
  exact continuous_const.mul (fixed_continuous c (show 0 ≤ 2*π by positivity))

theorem cf_parameter (c : Continuous f) (r : Continuous g)
    (h : ∀ t x, HasDerivAt (fun u => f (u,x)) (g (t,x)) t) (n : ℤ) (t : ℝ) :
    HasDerivAt (fun u => cf 0 (slice f u) n) (cf 0 (slice g t) n) t := by
  have v : Continuous (fun z : ℝ × ℝ => conj (Frequency.mode 0 n z.2)) :=
    ((mode_cont 0 n).comp continuous_snd).star
  apply HasDerivAt.const_mul
  exact fixed_deriv (F := fun z => conj (Frequency.mode 0 n z.2)*f z)
    (G := fun z => conj (Frequency.mode 0 n z.2)*g z) (v.mul c) (v.mul r)
    (fun u x => (h u x).const_mul (conj (Frequency.mode 0 n x))) 0 (2*π) t

end Evolution

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Evolution.cf_continuous
#print axioms MigrationGeometry.Carrier.Evolution.cf_parameter
