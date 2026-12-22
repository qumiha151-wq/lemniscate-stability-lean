import Migration.Carrier.Center.MultiplierChange

/-! # The commutator on two-frequency inputs, with all fast orders preserved -/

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

def columns (L : (ℤ → E) → (ℤ → F)) (x : ℤ → ℤ → E) (n l : ℤ) :=
  L (Function.swap x l) n

theorem mixed_change {d : ℕ} (s : Scales N R η) (u : d ≤ k) (p : Majorant k M)
    (w : ∀ i z, ‖P i z‖ ≤ M i * ‖z‖) (a : Mixed wt 0 wt j x) :
    Mixed (weight N) d wt j (columns (correction R k P) x) ∧
    mixedNorm (weight N) d wt j (columns (correction R k P) x) ≤
      (k * η * mom M k) * mixedNorm wt 0 wt j x := by
  have z := a.flip wt_pos wt_pos
  obtain ⟨b,l⟩ := z.bound (w := weight N)
    (y := fun i => correction R k P (Function.swap x i)) (m := d)
    (C := k * η * mom M k) (fun i => (wt_pos i).le) (long_weight N).nn
    (fun _ r => (sum_change s u p w r).2)
  rw [← b.flip_norm wt_pos (weight_pos N),a.flip_norm wt_pos wt_pos] at l
  exact ⟨b.flip wt_pos (weight_pos N),l⟩

theorem mixed_exchange (s : Scales N R η) (p : Majorant k M)
    (w : ∀ i z, ‖P i z‖ ≤ M i * ‖z‖) (a : Mixed wt 0 wt j x) :
    columns (applySeries P) (scale (taper R k) x) =
      scale (taper R k) (columns (applySeries P) x) + columns (correction R k P) x :=
  funext fun n => funext fun l => congrFun
    (exchange s p w ((a.flip wt_pos wt_pos).row l)) n

end Center

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Center.mixed_change
#print axioms MigrationGeometry.Carrier.Center.mixed_exchange
