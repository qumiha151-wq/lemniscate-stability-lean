import LengthGrowth.TwoEnds.ArmSolver

/-! # Splitting the forcing for two independent moving lengths -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows

open Edge
variable {x y : Jet} {a : Profile} {K : E →L[ℂ] H} {J : D →L[ℂ] H}

variable {η : ℝ}

open Join
variable {L : ℝ → ℝ} {w l : ℝ}

variable {m : ℝ} {M : ArmModel a}
variable (c : ArmSolver M η) (r : Chart evenA η)
variable (P : SideWindows l a.w) (Q : SideWindows m a.w)

def centerLoads : Loads →L[ℝ] Loads := (first P.d).prodMap (first Q.d)

def endLoad : Loads →L[ℝ] Forcing :=
  (second P.R P.d).comp (ContinuousLinearMap.fst ℝ Forcing Forcing)

def swapLoads : Loads →L[ℝ] Loads :=
  (ContinuousLinearEquiv.prodComm ℝ Forcing Forcing).toContinuousLinearMap

theorem swapLoads_norm (g : Loads) : ‖g.swap‖ = ‖g‖ := by
  rw [Prod.norm_def,Prod.norm_def]
  exact max_comm _ _

theorem swap_center (g : Loads) : centerLoads Q P g.swap = (centerLoads P Q g).swap := rfl

theorem centerLoads_norm (g : Loads) : ‖centerLoads P Q g‖ ≤ ‖g‖ := by
  rw [Prod.norm_def,Prod.norm_def]
  exact max_le_max (first_norm P.d _) (first_norm Q.d _)

theorem endLoad_norm (g : Loads) : ‖endLoad P g‖ ≤ ‖g‖ :=
  (second_norm P.R P.d g.1).trans (norm_fst_le g)

def assembleArm : Loads →L[ℝ] (Time Free × Time E) :=
  (c.P.comp (centerLoads P Q)).prod (r.P.comp (endLoad P))

def centerCost := 1 + max ‖c.P‖ ‖r.P‖

theorem centerCost_pos : 0 < centerCost c r := by unfold centerCost; positivity

theorem assembleArm_bound (g : Loads) : ‖assembleArm c r P Q g‖ ≤ centerCost c r * ‖g‖ := by
  have i : ‖c.P‖ ≤ centerCost c r :=
    (le_max_left _ _).trans (le_add_of_nonneg_left zero_le_one)
  have j : ‖r.P‖ ≤ centerCost c r :=
    (le_max_right _ _).trans (le_add_of_nonneg_left zero_le_one)
  rw [Prod.norm_def]
  exact max_le ((c.P.le_opNorm _).trans (mul_le_mul i (centerLoads_norm P Q g)
    (norm_nonneg _) (centerCost_pos c r).le))
    ((r.P.le_opNorm _).trans (mul_le_mul j (endLoad_norm P g)
      (norm_nonneg _) (centerCost_pos c r).le))

def oneError : Loads →L[ℝ] Forcing :=
  ((P.error M.perturb).restrictScalars ℝ).comp (assembleArm c r P Q)

def bothErrors : Loads →L[ℝ] Loads :=
  (oneError c r P Q).prod ((oneError c r Q P).comp swapLoads)

theorem oneError_bound (h : ‖P.error M.perturb‖ ≤ (1/2)/centerCost c r) (g : Loads) :
    ‖oneError c r P Q g‖ ≤ 1/2 * ‖g‖ := by
  have h₀ := centerCost_pos c r
  refine ((P.error M.perturb).le_opNorm (assembleArm c r P Q g)).trans ?_
  exact (mul_le_mul h (assembleArm_bound c r P Q g) (norm_nonneg _) (by positivity)).trans_eq
    (by rw [← mul_assoc,div_mul_cancel₀ _ h₀.ne'])

theorem bothErrors_bound (p : ‖P.error M.perturb‖ ≤ (1/2)/centerCost c r)
    (q : ‖Q.error M.perturb‖ ≤ (1/2)/centerCost c r) : ‖bothErrors c r P Q‖ ≤ 1/2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro g
  rw [Prod.norm_def]
  apply max_le (oneError_bound c r P Q p g)
  exact (oneError_bound c r Q P q g.swap).trans_eq (by rw [swapLoads_norm])

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.centerLoads_norm
#print axioms LengthGrowth.TwoEnds.assembleArm_bound
#print axioms LengthGrowth.TwoEnds.bothErrors_bound
