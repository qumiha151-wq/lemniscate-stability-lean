import Migration.Carrier.Macro.SamplingEvolution

/-! # Finite time approximation of each Duhamel entry and its gap product -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 66000
set_option backward.isDefEq.respectTransparency false
namespace Macro

open Frequency Evolution
variable {a b d : ℝ}

namespace Law
variable (D : Law a b d)
variable (l : a ≤ b)

theorem kernel_approx (j : Slot) (n : ℤ) :
    Approximable ((D.kernel l j n).comp (incl a b)) := by
  let z := (Pi.single 0 1 : ℤ → ℂ) (n-j.2)
  let Y : Paths a b →L[ℂ] Paths a b :=
    z • (ContinuousLinearMap.id ℂ _) - (speed j:ℂ) • (D.drag l j n).comp (incl a b)
  apply time_sampling _ Y
  intro x
  change Evolves (D.kernel l j n (incl a b x))
    (incl a b (z • x - (speed j:ℂ) • D.drag l j n (incl a b x)))
  rw [map_sub,map_smul,map_smul]
  exact D.rate.entry_evolves (direct l) (speed j) (n-j.2) (incl a b x)

theorem summand_approx (i j : Slot) (n : ℤ) :
    Approximable ((D.summand l i j n).comp (incl a b)) :=
  (D.kernel_approx l j n).push
    (ContinuousLinearMap.mul ℂ (Paths a b) (D.gap i j n))

theorem norm_converges {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (T : ℤ → E →L[ℂ] F) (s : Summable fun i => ‖T i‖) :
    HasSum T (∑' i, T i) := s.of_norm.hasSum

theorem summand_series (i j : Slot) :
    HasSum (D.summand l i j) (D.remainder l i j) := by
  obtain ⟨_,_,v⟩ := D.remainder_envelope l 0
  obtain ⟨B,p,s,r⟩ := v i j
  have u : Summable (fun n => ‖D.summand l i j n‖) :=
    s.summable.of_nonneg_of_le (fun n => norm_nonneg (D.summand l i j n))
      (fun n => (D.summand l i j n).opNorm_le_bound (p n) (r n))
  exact norm_converges (D.summand l i j) u

theorem remainder_approx (i j : Slot) :
    Approximable ((D.remainder l i j).comp (incl a b)) :=
  approximable_series (((ContinuousLinearMap.compL ℂ (Paths a b) (Data a b)
    (Paths a b)).flip (incl a b)).hasSum (D.summand_series l i j))
    (D.summand_approx l i j)

end Law

end Macro

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Macro.Law.remainder_approx
