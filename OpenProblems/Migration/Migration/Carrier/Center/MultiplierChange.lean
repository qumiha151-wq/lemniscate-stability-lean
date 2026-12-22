import Migration.Carrier.Center.MultiplierStep

/-! # The weighted commutator estimate and the exact conjugation identity -/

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
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {P : ℤ → E →L[ℂ] F} {M : ℤ → ℝ}
variable [CompleteSpace F]

def applySeries (P : ℤ → E →L[ℂ] F) := conv (fun i => ⇑(P i))

def correction (R : ℤ) (k : ℕ) (P : ℤ → E →L[ℂ] F) (f : ℤ → E) (n : ℤ) :=
  ∑' i, change R k P f i n

theorem sum_change (s : Scales N R η) (d : j ≤ k) (p : Majorant k M)
    (w : ∀ i z, ‖P i z‖ ≤ M i * ‖z‖) (a : OrderSum wt 0 f) :
    (∀ n, HasSum (fun i => change R k P f i n) (correction R k P f n)) ∧
    OrderSum (weight N) j (correction R k P f) ∧
    orderNorm (weight N) j (correction R k P f) ≤
      (k * η * mom M k) * orderNorm wt 0 f := by
  have t := (p.sum.mul_left (k * η)).mul_right (orderNorm wt 0 f)
  obtain ⟨e,r,l⟩ := series_control (long_weight N) t (one_change s d w a)
  rw [tsum_mul_right,tsum_mul_left] at l
  exact ⟨fun n => (e n).hasSum,r,l⟩

theorem exchange (s : Scales N R η) (p : Majorant k M)
    (w : ∀ i z, ‖P i z‖ ≤ M i * ‖z‖) (a : OrderSum wt 0 f) :
    applySeries P (smooth R k f) =
      smooth R k (applySeries P f) + correction R k P f := by
  funext n
  have v := (wt_weight.conv p.nn p.weaken.sum (T := fun i => ⇑(P i)) w a).1 n
  have t := (sum_change s le_rfl p w a).1 n
  apply HasSum.tsum_eq
  apply ((v.const_smul (taper R k n:ℂ)).add t).congr_fun
  intro i
  simp only [smooth,change,map_smul,Complex.ofReal_sub,sub_smul,add_sub_cancel]

end Center

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Center.sum_change
#print axioms MigrationGeometry.Carrier.Center.exchange
