import Migration.Carrier.Center.NarrowJacobi

/-! # Error in commuting the time coefficient through smoothed restriction -/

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

def mult (m : ℤ) := T.op (h.multiplier g m)

def delta (N R : ℤ) (k : ℕ) (x : ℤ → ℤ → E) :=
  fold N 0 (columns (correction R k (mult h g T)) x)

theorem delta_bound (s : Scales N R η) (d : j ≤ k) (a : Mixed wt 0 wt j x) :
    OrderSum (weight N) j (delta h g T N R k x) ∧
    orderNorm (weight N) j (delta h g T N R k x) ≤
      k * η * orderNorm wt k (h.multiplier g) * mixedNorm wt 0 wt j x := by
  obtain ⟨v,w⟩ := mixed_change (P := mult h g T) s d (h.multiplier_norm g k)
    (fun i => T.bound _) a
  obtain ⟨t,e⟩ := narrow s.period v
  exact ⟨t,e.trans w⟩

theorem change_row (s : Scales N R η) (k : ℕ) (a : Mixed wt 0 wt j x)
    (e : ∀ m l, HasSum (fun i => mult h g T i (x (m-i) l)) (u m l - z m l))
    (m l : ℤ) :
    HasSum (fun i => mult h g T i (scale (taper R k) x (m-i) l))
      (scale (taper R k) u m l - scale (taper R k) z m l +
        columns (correction R k (mult h g T)) x m l) := by
  have w := (sum_change (P := mult h g T) s le_rfl (h.multiplier_norm g k)
    (fun i => T.bound _) ((a.flip wt_pos wt_pos).row l)).1 m
  simp only [scale,Pi.smul_apply,← smul_sub]
  apply (((e m l).const_smul (taper R k m:ℂ)).add w).congr_fun
  intro i
  simp only [change,Function.swap,map_smul,Complex.ofReal_sub,sub_smul,add_sub_cancel]

end Center

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Center.delta_bound
#print axioms MigrationGeometry.Carrier.Center.change_row
