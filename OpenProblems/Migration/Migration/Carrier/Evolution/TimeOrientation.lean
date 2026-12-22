import Migration.Carrier.Evolution.ImpulseEquation

/-! # Forward and backward initial times and a common absolute-mass comparison -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Evolution
variable {a b d ν t s M : ℝ} {f : ℝ → ℂ}

def start (ν a b : ℝ) := if 0 ≤ ν then a else b
def fade (d ν t s : ℝ) := Real.exp (-d*(ν*(t-s)))
def timeMass (a b : ℝ) (f : ℝ → ℂ) := ∫ t in a..b, ‖f t‖
def control (d ν a b : ℝ) (f : ℝ → ℂ) (t : ℝ) :=
  ∫ s in start ν a b..t, fade d ν t s * ‖f s‖

theorem timeMass_nn (h : a ≤ b) (f : ℝ → ℂ) : 0 ≤ timeMass a b f :=
  intervalIntegral.integral_nonneg h (fun _ _ => norm_nonneg _)

theorem start_in (ν : ℝ) (h : a ≤ b) : start ν a b ∈ Icc a b := by
  unfold start
  split
  · exact left_mem_Icc.mpr h
  exact right_mem_Icc.mpr h

theorem forward (h : t ∈ Icc a b) (u : s ∈ uIcc (start ν a b) t) :
    s ∈ Icc a b ∧ 0 ≤ ν*(t-s) := by
  have p := start_in ν (h.1.trans h.2)
  have v := (uIcc_subset_Icc p h) u
  refine ⟨v,?_⟩
  unfold start at u
  split at u
  · rw [uIcc_of_le h.1] at u
    exact mul_nonneg (by assumption) (sub_nonneg.mpr u.2)
  · rw [uIcc_of_ge h.2] at u
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (sub_nonpos.mpr u.1)

theorem fade_pos (d ν t s : ℝ) : 0 < fade d ν t s := Real.exp_pos _

theorem fade_one (p : 0 ≤ d) (w : 0 ≤ ν*(t-s)) : fade d ν t s ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr p) w)

theorem fade_cont (d ν : ℝ) : Continuous (Function.uncurry (fade d ν)) :=
  (continuous_const.mul (continuous_const.mul (continuous_fst.sub continuous_snd))).rexp

theorem control_cont (d ν a b : ℝ) (j : Continuous f) : Continuous (control d ν a b f) :=
  varying_continuous (F := fun p => fade d ν p.1 p.2 * ‖f p.2‖)
    ((fade_cont d ν).mul (j.norm.comp continuous_snd)) continuous_const continuous_id

end Evolution

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Evolution.forward
#print axioms MigrationGeometry.Carrier.Evolution.fade_one
#print axioms MigrationGeometry.Carrier.Evolution.control_cont
