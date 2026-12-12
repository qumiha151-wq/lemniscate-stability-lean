import Migration.EnergyPack

/-! From row-wise middle digits to an exact Laurent square mass. -/

noncomputable section
namespace MigrationGeometry.RestartDuhamel.Laurent.EnergyDigit

structure Ready (p : Series) : Prop where
  box : Box 20 10800 p
  integral : IntegerRows p
  symmetric : SelfConj p
  height : 2*(mass p)^2 < 2^320

def RowCheck (p : Series) (j value : ℤ) : Prop :=
  ∃ r : ℤ, (r:ℝ)=(pack p j 10800 320 ^ 2).re ∧ read 320 21600 r=value

theorem Ready.exact {p : Series} (h : Ready p) {j value : ℤ}
    (a : RowCheck p j value) : rowEnergy p j=(value:ℝ) := by
  obtain ⟨r,rv,rfl⟩ := a
  have hb : Box 20 (↑(10800:ℕ)) p := by norm_num; exact h.box
  exact (read_energy hb h.integral h.symmetric j rv h.height).symm

theorem Ready.total {p : Series} (h : Ready p) (v : ℤ → ℤ)
    (hv : ∀ j∈Finset.Icc (-20:ℤ) 20, RowCheck p j (v j)) :
    squareMass p = ((∑ j∈Finset.Icc (-20:ℤ) 20, v j : ℤ):ℝ) := by
  rw [split_energy h.box,Int.cast_sum]
  exact Finset.sum_congr rfl fun j hj => h.exact (hv j hj)

theorem Ready.scaled {p q : Series} (h : Ready p) (v : ℤ → ℤ)
    (hv : ∀ j∈Finset.Icc (-20:ℤ) 20, RowCheck p j (v j))
    {n m : ℕ} (eqn : p=scale (2^n) q)
    (cap : (∑ j∈Finset.Icc (-20:ℤ) 20, v j) * 10^m ≤ (2^n)^2) :
    squareMass q ≤ 1/10^m := by
  have e := h.total v hv
  rw [eqn,show (2:ℂ)^n=↑((2:ℝ)^n) by push_cast; rfl,square_scale] at e
  have d : ((∑ j∈Finset.Icc (-20:ℤ) 20, v j : ℤ):ℝ)*10^m ≤ (2^n)^2 := by
    exact_mod_cast cap
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show 0<((2:ℝ)^n)^2 by positivity)
  rw [←mul_assoc,e,mul_one]
  exact d

end MigrationGeometry.RestartDuhamel.Laurent.EnergyDigit
#print axioms MigrationGeometry.RestartDuhamel.Laurent.EnergyDigit.Ready.scaled
