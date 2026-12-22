import Migration.Carrier.Comparison.LinkedHistories

/-! # The slow translation and exact alignment on one terminal slice -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Comparison

section
open Terminal Modulation Orbit Release Departure Reconstruction
variable {Y : ℝ → ℝ → ℂ} {A B a b F G η r t d : ℝ} {N : ℤ} {j : ℕ}
  {W : Background Y A 0} {D : Branch}
variable {X₀ X U : Sequence}

variable {Z : ℝ → ℝ → ℂ}

abbrev Offsets := ℤ → ℝ → ℂ

structure Admissible (N : ℤ) (j : ℕ) (u : ℝ → ℂ) (F G : ℝ) : Prop where
  bounded : ∀ x, ‖u x‖ ≤ F
  periodic : Function.Periodic u ((N:ℝ)*(2*π))
  differentiable : Differentiable ℝ u
  small : Static N j (deriv u) (G*(N:ℝ)⁻¹)

def remainder (γ : ℝ → ℂ) (Z : ℝ → ℝ → ℂ) (X : Sequence) : Offsets :=
  fun N => X N 0 - reference γ Z N 0

def shifted (γ : ℝ → ℂ) (Z : ℝ → ℝ → ℂ) (V : Offsets) : Sequence :=
  fun N t => reference γ Z N t + V N

theorem terminal_phase (W : Background Y A 0) : Phase (Y 0) := by
  have t := right_mem_Icc.mpr W.lt.le
  exact ⟨smooth_slice (W.control.base.smooth 0 t),W.cycle 0,W.control.base.regular 0 t⟩

theorem shifted_start (γ : ℝ → ℂ) (Z : ℝ → ℝ → ℂ) (X : Sequence) (N : ℤ) :
    shifted γ Z (remainder γ Z X) N 0 = X N 0 := add_sub_cancel _ _

variable (v : Linked D W r j X₀ X U F G)
include v

theorem Linked.translation :
    ∀ᶠ N : ℤ in atTop, Admissible N j (U N 0) F G := by
  filter_upwards [v.runs] with N h
  have o := right_mem_Icc.mpr h.1.clock.le
  exact ⟨h.2.fast.size 0 o,h.2.periodU 0,h.2.regularU 0,h.2.baseSlope 0 o⟩

theorem Linked.base_identity (l : Z 0 = D.trajectory r 0) :
    ∀ᶠ N : ℤ in atTop, reference (Y 0) Z N 0 =
      pose Y N 0 + release D Y (N:ℝ)⁻¹ r 0 := by
  filter_upwards [v.runs] with N h
  have e := reference_zero Y Z N 0
  rw [l,placement_eq D W.control.base h.1.small (right_mem_Icc.mpr W.lt.le),add_zero,
    add_zero] at e
  exact e.symm

theorem Linked.placed (l : Z 0 = D.trajectory r 0) :
    ∀ᶠ N : ℤ in atTop, Spatial (j+1)
      (X N 0 - shifted (Y 0) Z (fun N => U N 0) N 0) (G*(N:ℝ)⁻¹) := by
  filter_upwards [v.runs,v.base_identity l] with N h k
  rw [shifted,k]
  exact h.2.position _ (right_mem_Icc.mpr h.1.clock.le)

end

/-! ## The exact offset and the original slow offset on the same terminal slice -/

section
open Terminal Modulation Orbit Release Departure Reconstruction
variable {Y : ℝ → ℝ → ℂ} {A B a b F G η r t d : ℝ} {N : ℤ} {j : ℕ}
  {W : Background Y A 0} {D : Branch}
variable {X₀ X U : Sequence}

variable {Z : ℝ → ℝ → ℂ}


variable (v : Linked D W r j X₀ X U F G) (w : Forward Z) (l : Z 0 = D.trajectory r 0)

include v w l
theorem Linked.remaining :
    ∀ᶠ N : ℤ in atTop, Admissible N j (remainder (Y 0) Z X N) (F+G) G := by
  filter_upwards [v.runs,v.base_identity l,v.placed l,v.translation,eventually_gt_atTop (0:ℤ)]
    with N u e p c n
  have d : remainder (Y 0) Z X N =
      (X N 0 - shifted (Y 0) Z (fun N => U N 0) N 0) + U N 0 := by
    unfold remainder shifted
    abel
  constructor
  · intro x
    rw [d,Pi.add_apply]
    have b := p.bound 0 (by omega) x
    rw [iteratedDeriv_zero] at b
    exact (norm_add_le _ _).trans
      ((add_le_add (b.trans (mul_le_of_le_one_right v.nonneg (unit_e n))) (c.bounded x)).trans
        (add_comm _ _).le)
  · exact (u.2.periodX 0).sub (reference_closed (terminal_phase W) w n 0)
  · rw [d]
    exact (p.smooth.differentiable (by simp)).add c.differentiable
  · rw [remainder,e]
    exact u.2.totalSlope 0 (right_mem_Icc.mpr u.1.clock.le)

theorem Linked.initial_discrepancy :
    ∀ᶠ N : ℤ in atTop, Static N j
      (deriv (X N 0 - shifted (Y 0) Z (fun N => U N 0) N 0)) (2*G*(N:ℝ)⁻¹) := by
  filter_upwards [v.remaining w l,v.translation] with N a b
  have e : X N 0 - shifted (Y 0) Z (fun N => U N 0) N 0 =
      remainder (Y 0) Z X N - U N 0 := by
    unfold shifted remainder
    abel
  rw [e,show deriv (remainder (Y 0) Z X N - U N 0) =
    deriv (remainder (Y 0) Z X N) - deriv (U N 0) from
      funext fun x => deriv_sub (a.differentiable x) (b.differentiable x),two_mul,add_mul]
  exact a.small.sub b.small

end

end Comparison

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Comparison.shifted_start
#print axioms MigrationGeometry.Carrier.Comparison.Linked.translation
#print axioms MigrationGeometry.Carrier.Comparison.Linked.placed
#print axioms MigrationGeometry.Carrier.Comparison.Linked.remaining
#print axioms MigrationGeometry.Carrier.Comparison.Linked.initial_discrepancy
