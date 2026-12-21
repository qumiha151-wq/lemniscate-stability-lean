import PenalizedMigration.Carrier.UniformPenalty

/-! # A continuously differentiable primitive for the part below a chosen height -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Gap.Penalty
open Repeat RestartDuhamel.Charge
variable {v : ℂ} {X Y : ℝ → ℂ} {a r B R Γ γ : ℝ} {F : ℝ → ℝ → ℂ}
variable {f g k : ℝ → ℝ} {x y H : ℝ}

def ramp (x : ℝ) := max x 0

theorem ramp_cont : Continuous ramp := continuous_id.max continuous_const

theorem ramp_int (x : ℝ) : prim ramp x = (ramp x)^2/2 := by
  unfold prim
  rcases le_total 0 x with h|h
  · have d (t : ℝ) : HasDerivAt (fun s : ℝ => s^2/2) t t := by
      apply (((hasDerivAt_id' t).pow 2).div_const 2).congr_deriv
      norm_num
    have j : EqOn ramp id (uIcc 0 x) := by
      rw [uIcc_of_le h]
      exact fun _ i => max_eq_left i.1
    rw [intervalIntegral.integral_congr j,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f' := id) (fun t _ => d t)
        (continuous_id.intervalIntegrable _ _),ramp,max_eq_left h]
    norm_num
  have j : EqOn ramp (fun _ => 0) (uIcc 0 x) := by
    rw [uIcc_of_ge h]
    exact fun _ i => max_eq_right i.2
  rw [intervalIntegral.integral_congr j,ramp,max_eq_right h]
  simp

theorem ramp_square (x : ℝ) :
    HasDerivAt (fun t => ramp t ^ 2) (2 * ramp x) x := by
  have j : (fun t => ramp t ^ 2) = (fun t => 2 * prim ramp t) := by
    funext t
    rw [ramp_int]
    ring
  rw [j]
  exact (prim_d ramp_cont x).const_mul 2

theorem projected_d {z : ℂ} (h : HasDerivAt X z x) (v : ℂ) :
    HasDerivAt (height v ∘ X) (height v z) x :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (h.const_mul (conj v))

theorem projected_le (u : ‖v‖ = 1) (z : ℂ) : |height v z| ≤ ‖z‖ :=
  (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul,Complex.norm_conj,u,one_mul])

end Gap.Penalty

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Gap.Penalty.ramp_square
#print axioms MigrationGeometry.Carrier.Gap.Penalty.projected_d
