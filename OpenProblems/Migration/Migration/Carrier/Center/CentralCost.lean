import Migration.Carrier.Center.CentralEquation

/-! # Uniform constants for the two residual terms at phase zero -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Center
open Frequency Evolution LongPeriod
variable {N R m i r l q : ℤ} {j k : ℕ} {η : ℝ}
variable {E : Type*} [NormedAddCommGroup E] {f : ℤ → E} {x : ℤ → ℤ → E}
variable [NormedSpace ℂ E]
variable [CompleteSpace E]
variable {A B d a b σ : ℝ} {c : ℝ × ℝ → ℝ} {S : Scale a b E}
  (h : Rate c A B d) (g : Clock A B a b σ) (T : Times S)
  {y : ℤ → ℤ → Paths a b} {z u : ℤ → ℤ → E}

def jacCost (j : ℕ) := cellCost jacU jacV j * (2 * cellCost jacU jacV (j+4))

theorem jacCost_pos (j : ℕ) : 0 < jacCost j :=
  mul_pos (cost_positive _) (mul_pos (by norm_num) (cost_positive _))

theorem jacobi_zero (v : Mixed wt 0 wt (j+4) x) :
    Mixed wt 0 wt j (Frozen.jacobi 0 ∘ x) ∧
    mixedNorm wt 0 wt j (Frozen.jacobi 0 ∘ x) ≤ jacCost j * mixedNorm wt 0 wt (j+4) x := by
  obtain ⟨D⟩ := jacobi_basis (by simp : |(0:ℝ)| ≤ 1)
  apply v.bound (fun i => (wt_pos i).le) (fun i => (wt_pos i).le)
  intro n r
  rw [jacCost,mul_assoc]
  exact (Frozen.jacobi_bound D (by simp) r).2

theorem phase_bound (s : Scales N R η) (d : j+4 ≤ k) (v : Mixed wt 0 wt (j+4) x)
    {C : ℝ} (q : orderNorm wt j (h.multiplier g) ≤ C) :
    OrderSum (weight N) j (phaseTerm h g T N R k x) ∧
    orderNorm (weight N) j (phaseTerm h g T N R k x) ≤
      η * (C * mom shiftKernel j) * mixedNorm wt 0 wt (j+4) x := by
  obtain ⟨b,f⟩ := lower_fast v (show j+3 ≤ j+4 by omega)
  obtain ⟨l,u⟩ := central_error s d b
  obtain ⟨_,a,w⟩ := times_bound h g T s.period l
  have t := u.trans (mul_le_mul_of_nonneg_left f (mul_nonneg s.positive.le (shift_major _).nonneg))
  have e := (norm_nn (fun i => (wt_pos i).le) _ _).trans q
  exact ⟨a,w.trans ((mul_le_mul q t (norm_nn (long_weight _).nn _ _) e).trans_eq (by ring))⟩

end Center

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Center.jacobi_zero
#print axioms MigrationGeometry.Carrier.Center.phase_bound
