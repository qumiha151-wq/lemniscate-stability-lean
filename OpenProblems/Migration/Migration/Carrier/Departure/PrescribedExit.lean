import Migration.Carrier.Departure.ExactProjection

/-! # A sharp ancient history with the prescribed terminal ground projection -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Departure

section
open Frequency CellFourier Modulation Modulation.Vertical
namespace Branch
variable (A : Branch) (i : Fin 6) (z : Parameters)
open Strip
variable {a t : ℝ}
variable {d : ℝ}

def heightBound (A : Branch) := (A.seed_bounded 0).choose

theorem moment_error {f : ℝ → ℝ} {r B : ℝ}
    (c : Continuous f) (h : ∀ x, |f x-r*A.V.v x| ≤ B) :
    |moment A.V.v f - r| ≤ A.heightBound * B * (2*π) := by
  have q : r = ∫ s in (0:ℝ)..2*π, r*(A.V.v s*A.V.v s) := by
    rw [intervalIntegral.integral_const_mul]
    change r = r * mass A.V.v
    rw [A.unit,mul_one]
  conv_lhs => rhs; rhs; rw [q]
  rw [moment,prim,← intervalIntegral.integral_sub
    (f:=fun x => A.V.v x * f x) (g:=fun x => r*(A.V.v x*A.V.v x))
    ((A.V.cv.mul c).intervalIntegrable _ _)
    ((continuous_const.mul (A.V.cv.mul A.V.cv)).intervalIntegrable _ _)]
  have l : ∀ x ∈ uIoc (0:ℝ) (2*π),
      ‖A.V.v x*f x - r*(A.V.v x*A.V.v x)‖ ≤ A.heightBound * B := by
    intro x _
    rw [show A.V.v x*f x - r*(A.V.v x*A.V.v x) =
      A.V.v x * (f x-r*A.V.v x) by ring,norm_mul]
    have v : ‖A.V.v x‖ ≤ A.heightBound := (A.seed_bounded 0).choose_spec x
    exact mul_le_mul v (by rw [Real.norm_eq_abs]; exact h x) (norm_nonneg _)
      ((norm_nonneg _).trans v)
  simpa only [Real.norm_eq_abs,sub_zero,abs_of_pos period_pos] using
    (intervalIntegral.norm_integral_le_of_norm_le_const (f:=fun x => A.V.v x*f x - r*(A.V.v x*A.V.v x)) l)

end Branch

end

/-! ## Uniform estimates expressed in units of the prescribed amplitude -/

section
open Frequency CellFourier Modulation Modulation.Vertical
namespace Branch
variable (A : Branch) (i : Fin 6) (z : Parameters)
open Strip
variable {a t : ℝ}
variable {d : ℝ}

theorem parameter_bound (h : A.Matches d) :
    A.cut d ^ 2 ≤ (A.δ/2)⁻¹ * d := by
  rw [← div_eq_inv_mul,le_div_iff₀ (half_pos A.pos),mul_comm]
  exact h.2.2.1

theorem decay_prescribed (k l : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ d, A.Matches d → ∀ t ≤ (0:ℝ), ∀ x,
      |iteratedDeriv l (fun y => iteratedDeriv k (fun s =>
        A.displacement (A.cut d) s y) t) x| ≤ C*d*exp (growth*t) := by
  obtain ⟨C,v,e⟩ := A.decay k l
  refine ⟨C*(A.δ/2)⁻¹,mul_nonneg v (inv_pos.mpr (half_pos A.pos)).le,
    fun d h t p x => ?_⟩
  have a : |A.cut d| ≤ 1/4 := by rw [abs_of_pos h.1]; exact h.2.1
  rw [mul_assoc C]
  exact (e _ a t p x).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (A.parameter_bound h) v) (exp_pos _).le)

def quadratic (A : Branch) := ((A.δ/2)⁻¹)^2 * (cost A.j * ‖A.X‖)

theorem raw_estimate (h : A.Matches d) (x : ℝ) :
    |A.channel i (A.cut d,x) - A.cut d^2 * A.δ * select (seed A.V x) i| ≤
      A.quadratic*d^2 := by
  let a := A.cut d
  have l := h.1
  have b := h.2.1
  have p : a ∈ band := ⟨by unfold a; linarith,by unfold a; linarith⟩
  let u : Amplitude := ⟨a^2,sq_pos_of_pos l,(square_bound p).le⟩
  apply (profile_error i x A.V A.δ u A.D A.j A.X).trans
  have e := pow_le_pow_left₀ (sq_nonneg _) (A.parameter_bound h) 2
  rw [mul_pow] at e
  exact (mul_le_mul_of_nonneg_right e
    (mul_nonneg (cost_pos _).le (norm_nonneg A.X))).trans_eq (by unfold quadratic; ring)

theorem projection_error (h : A.Matches d) :
    |A.cut d ^ 2*A.δ - d| ≤ A.heightBound * (A.quadratic*d^2) * (2*π) := by
  let g := A.displacement (A.cut d) 0
  have v : Continuous g := (profile A.D A.j A.V A.δ A.X _).cv
  have e (x : ℝ) : |g x-A.cut d^2*A.δ*A.V.v x| ≤ A.quadratic*d^2 := by
    unfold g displacement
    rw [show clock (A.cut d^2) 0 = A.cut d^2 by simp [clock]]
    exact A.raw_estimate 0 h x
  have a := A.moment_error v e
  rw [show moment A.V.v g = d from h.2.2.2.1,abs_sub_comm] at a
  exact a

end Branch

end

/-! ## Second-order contact after matching the exact terminal projection -/

section
open Frequency CellFourier Modulation Modulation.Vertical
namespace Branch
variable (A : Branch) (i : Fin 6) (z : Parameters)
open Strip
variable {a t : ℝ}
variable {d : ℝ}

theorem normalized_estimate :
    ∃ C, 0 ≤ C ∧ ∀ d, A.Matches d → ∀ x,
      |A.channel i (A.cut d,x) - d*select (seed A.V x) i| ≤ C*d^2 := by
  obtain ⟨M,p⟩ := A.seed_bounded i
  let B := A.heightBound * A.quadratic * (2*π)
  let C := A.quadratic + B*M
  refine ⟨max C 0,le_max_right _ _,fun d h x => ?_⟩
  have l : |A.cut d^2*A.δ - d| ≤ B*d^2 := (A.projection_error h).trans_eq (by unfold B; ring)
  have v : |select (seed A.V x) i| ≤ M := by simpa only [Real.norm_eq_abs] using p x
  let f := select (seed A.V x) i
  have k : |A.cut d^2*A.δ*f - d*f| ≤ B*d^2*M := by
    rw [← sub_mul,abs_mul]
    exact mul_le_mul l v (abs_nonneg _) ((abs_nonneg _).trans l)
  exact (abs_sub_le _ (A.cut d^2*A.δ*f) _).trans
    ((add_le_add (A.raw_estimate i h x) k).trans
      ((show A.quadratic*d^2+B*d^2*M = C*d^2 by unfold C; ring).trans_le
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))))

theorem normalized_branch (j : ℕ) :
    ∃ A : Branch, A.j = j ∧ (∀ᶠ d in 𝓝[>] (0:ℝ), A.Matches d) ∧
      (∀ i, ∃ C, 0 ≤ C ∧ ∀ d, A.Matches d → ∀ x,
        |A.channel i (A.cut d,x) - d*select (seed A.V x) i| ≤ C*d^2) ∧
      ∀ k l : ℕ, ∃ C, 0 ≤ C ∧ ∀ d, A.Matches d → ∀ t ≤ (0:ℝ), ∀ x,
        |iteratedDeriv l (fun y => iteratedDeriv k (fun s =>
          A.displacement (A.cut d) s y) t) x| ≤ C*d*exp (growth*t) := by
  obtain ⟨B,p⟩ := exists_branch j
  exact ⟨B,p,B.prescribed,B.normalized_estimate,B.decay_prescribed⟩

end Branch

end

end Departure

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Departure.Branch.moment_error
#print axioms MigrationGeometry.Carrier.Departure.Branch.decay_prescribed
#print axioms MigrationGeometry.Carrier.Departure.Branch.projection_error
#print axioms MigrationGeometry.Carrier.Departure.Branch.normalized_branch
