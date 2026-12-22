import Migration.Carrier.Center.CentralPhase

/-! # The smoothed restriction commutes with time maps and preserves the integrated time derivative -/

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
variable {a b : ℝ}

def down (N R : ℤ) (k : ℕ) (x : ℤ → ℤ → E) := fold N 0 (scale (taper R k) x)

omit [CompleteSpace E] in
theorem scaled (s : Scales N R η) (k : ℕ) (a : Mixed wt 0 wt j x) :
    Mixed wt 0 wt j (scale (taper R k) x) :=
  forget (scaled_norm s le_rfl a (k := k)).1

theorem down_bound (s : Scales N R η) (u : j ≤ k) (a : Mixed wt 0 wt j x) :
    OrderSum (weight N) j (down N R k x) ∧
    orderNorm (weight N) j (down N R k x) ≤ mixedNorm wt 0 wt j x := by
  obtain ⟨l,v⟩ := scaled_norm s u a
  obtain ⟨t,e⟩ := narrow s.period l
  exact ⟨t,e.trans v⟩

theorem down_map {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (s : Scales N R η) (k : ℕ) (a : Mixed wt 0 wt j x) (L : E →L[ℂ] F) :
    L ∘ down N R k x = down N R k (fun m => L ∘ x m) := by
  funext n
  rw [Function.comp_apply,down,line_map N 0 (scaled s k a)]
  simp only [down,fold,scale,Function.comp_apply,Pi.smul_apply,map_smul]

theorem down_evolves (s : Scales N R η) (k : ℕ) (S : Scale a b E)
    {y : ℤ → ℤ → Paths a b} (v : Mixed wt 0 wt j y) (t : Mixed wt 0 wt j x)
    (e : ∀ m l, Evolves (y m l) (S.into (x m l))) (q : ℤ) :
    Evolves (down N R k y q) (S.into (down N R k x q)) := by
  apply line_evolves N 0 S (scaled s k v) (scaled s k t) _ q
  intro m l
  rw [scale,scale,Pi.smul_apply,Pi.smul_apply,map_smul]
  exact (e m l).smul _

end Center

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Center.down_bound
#print axioms MigrationGeometry.Carrier.Center.down_evolves
#print axioms MigrationGeometry.Carrier.Center.down_map
