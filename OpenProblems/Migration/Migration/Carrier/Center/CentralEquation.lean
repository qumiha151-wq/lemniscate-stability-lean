import Migration.Carrier.Center.SmoothedProduct

/-! # Two explicit errors suffice in the physical equation for a smoothed cell -/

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

def phaseTerm (N R : ℤ) (k : ℕ) (x : ℤ → ℤ → E) :=
  times h g T (fold N 0 (error N 0 (scale (taper R k) x)))

theorem identity (s : Scales N R η) (d : j+4 ≤ k)
    (e : Frozen.Equation h g T 0 u y z) (a : Mixed wt 0 wt j u)
    (b : Mixed wt 0 wt j z) (t : Mixed wt 0 wt j y)
    (v : Mixed wt 0 wt (j+4) (Frozen.pathValue S y)) :
    lhs h g T N (down N R k y) (down N R k z) - down N R k u =
      delta h g T N R k (Frozen.jacobi 0 ∘ Frozen.pathValue S y) +
        phaseTerm h g T N R k (Frozen.pathValue S y) := by
  let x := Frozen.pathValue S y
  have l := jacobi_mixed (by simp : |(0:ℝ)| ≤ 1) v
  have r := smoothed_product h g T s k l a b (fun m l => (e.1 m l).2)
  have w := (times_bound h g T s.period
    (central_error s d (lower_fast v (show j+3 ≤ j+4 by omega)).1).1).1
  have i := narrow_difference s k v
  rw [sub_eq_iff_eq_add] at i
  have o : S.out ∘ down N R k y = down N R k x := down_map s k t _
  rw [lhs,o]
  funext q
  have z' : times h g T (physical N (down N R k x)) q =
      (down N R k u q - down N R k z q + delta h g T N R k (Frozen.jacobi 0 ∘ x) q) +
        phaseTerm h g T N R k x q := by
    apply HasSum.tsum_eq
    apply ((r q).add (w q)).congr_fun
    intro m
    change T.op (h.multiplier g m) (physical N (down N R k x) (q-m)) = _
    rw [i,Pi.add_apply,map_add,add_comm]
    rfl
  rw [Pi.sub_apply,Pi.add_apply,z',Pi.add_apply,← add_assoc,← add_assoc,add_sub_cancel,add_assoc,add_sub_cancel_left]

end Center

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Center.identity
