import Migration.Carrier.Center.RateChange

/-! # An exact formula for multiplying a smoothed cell solution by the slow rate -/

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

theorem smoothed_product (s : Scales N R η) (k : ℕ) (a : Mixed wt 0 wt j x)
    (b : Mixed wt 0 wt j u) (t : Mixed wt 0 wt j z)
    (e : ∀ m l, HasSum (fun i => mult h g T i (x (m-i) l)) (u m l - z m l))
    (q : ℤ) :
    HasSum (fun i => mult h g T i (down N R k x (q-i)))
      (down N R k u q - down N R k z q + delta h g T N R k x q) := by
  have w := (mixed_change (P := mult h g T) s le_rfl (h.multiplier_norm g k)
    (fun i => T.bound _) a).1
  exact line_series N 0 (scaled s k a) (P := mult h g T) (rate_bounded h g T)
    (y := scale (taper R k) u - scale (taper R k) z +
      columns (correction R k (mult h g T)) x)
    (((fold_sum N 0 (scaled s k b) q).sub (fold_sum N 0 (scaled s k t) q)).add
      (fold_sum N 0 (forget w) q)) (change_row h g T s k a e)

end Center

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Center.smoothed_product
