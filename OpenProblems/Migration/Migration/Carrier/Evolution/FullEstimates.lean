import Migration.Carrier.Evolution.ResponseOperator

/-! # Sharp bounds for a common operator on the two time spaces -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Evolution
variable {a b d ν M t : ℝ} {L : ℝ → ℝ → ℂ}

theorem path_weight {w : ℝ} (p : 0 ≤ w) {f : Paths a b} (u : 0 ≤ M)
    (v : ∀ t : Icc a b, w * ‖f t‖ ≤ M) : w * ‖f‖ ≤ M := by
  have k := path_bound (f := (w:ℂ) • f) u (fun t => by
    rw [ContinuousMap.smul_apply,norm_smul,Complex.norm_real,Real.norm_of_nonneg p]
    exact v t)
  rwa [norm_smul,Complex.norm_real,Real.norm_of_nonneg p] at k

namespace KernelBound
variable (h : KernelBound d ν a b M L) (l : a ≤ b)
include h

theorem solve_sup (f : Paths a b) :
    d*|ν| * ‖solveTime l h.cont (start ν a b) (incl a b f)‖ ≤ M * ‖f‖ := by
  rw [h.solve_eq]
  apply path_weight (mul_nonneg h.pos.le (abs_nonneg _)) (mul_nonneg h.nn (norm_nonneg _))
  exact fun t => h.sup (liftPath_cont l f) (fun s _ => liftPath_le l f s) t.property

theorem solve_mass (f : Data a b) :
    d*|ν| * ‖incl a b (solveTime l h.cont (start ν a b) f)‖ ≤ M * ‖f‖ := by
  let T := solveTime l h.cont (start ν a b)
  apply dense_inequality (f := fun x => d*|ν| * ‖incl a b (T x)‖)
    (g := fun x => M * ‖x‖)
    (continuous_const.mul ((incl a b).continuous.comp T.continuous).norm)
    (continuous_const.mul continuous_id.norm) _ f
  intro g
  unfold T
  rw [h.solve_eq,incl_norm l g,
    incl_norm_of_eq l (g := response L (start ν a b) (liftPath l g)) (fun _ => rfl)]
  exact h.mass l (liftPath_cont l g)

theorem solve_start (f : Data a b) :
    solveTime l h.cont (start ν a b) f ⟨start ν a b,start_in ν l⟩ = 0 := by
  let T := solveTime l h.cont (start ν a b)
  let t : Icc a b := ⟨start ν a b,start_in ν l⟩
  apply dense_identity (f := fun x => T x t) (g := fun _ => 0)
    (T.continuous.eval_const t) continuous_const _ f
  intro g
  unfold T
  rw [h.solve_eq]
  exact response_start ..

end KernelBound

end Evolution

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Evolution.KernelBound.solve_sup
#print axioms MigrationGeometry.Carrier.Evolution.KernelBound.solve_mass
#print axioms MigrationGeometry.Carrier.Evolution.KernelBound.solve_start
