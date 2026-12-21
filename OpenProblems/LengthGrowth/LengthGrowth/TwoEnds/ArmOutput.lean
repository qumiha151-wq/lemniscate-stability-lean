import LengthGrowth.TwoEnds.ArmMaps

/-! # Real-linear fields obtained from the common center and one reflected end -/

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

def armOutput : Loads →L[ℝ] Fields :=
  let F := (c.P.prod c.Q).comp (centerLoads P Q)
  let G := (r.P.prod r.Q).comp (endLoad P)
  let Z := ContinuousLinearMap.pi fun i => ((P.spaceCLM i).restrictScalars ℝ).comp
    (assembleArm c r P Q)
  Z.prod ((P.timeCLM.restrictScalars ℝ).comp (F.prod G))

theorem armOutput_apply (g : Loads) :
    armOutput c r P Q g = P.fields (c.P (centerLoads P Q g)) (c.Q (centerLoads P Q g))
      (r.P (endLoad P g)) (r.Q (endLoad P g)) := rfl

def armFactor : ℝ :=
  40 * bound * (‖c.P‖ + ‖r.P‖) +
    (‖c.Q‖ + ‖r.Q‖ + 41 * |a.w| * bound * (‖c.P‖ + ‖r.P‖))

theorem armFactor_nonneg : 0 ≤ armFactor c r := by
  have h := bound_nonneg
  unfold armFactor
  positivity

theorem on_input {X Y : Type} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedSpace ℝ X] [NormedSpace ℝ Y] (T : X →L[ℝ] Y) {x : X} {A : ℝ} (h : ‖x‖ ≤ A) :
    ‖T x‖ ≤ ‖T‖ * A := (T.le_opNorm x).trans (mul_le_mul_of_nonneg_left h (norm_nonneg _))

theorem armOutput_bound (hl : 1 ≤ l) (g : Loads) (i : Fin 5) :
    ‖(armOutput c r P Q g).1 i‖ + ‖(armOutput c r P Q g).2‖ ≤ armFactor c r * ‖g‖ := by
  have h := centerLoads_norm P Q g
  have k := endLoad_norm P g
  have b := bound_nonneg
  have e := add_le_add (on_input c.P h) (on_input r.P k)
  have j := add_le_add (on_input c.Q h) (on_input r.Q k)
  rw [← add_mul] at e j
  refine (add_le_add (P.space_norm _ _ i) (P.time_norm hl _ _ _ _)).trans ?_
  unfold armFactor
  rw [add_mul,add_mul (‖c.Q‖ + ‖r.Q‖),mul_assoc (40 * bound),mul_assoc (41 * |a.w| * bound)]
  exact add_le_add (mul_le_mul_of_nonneg_left e (by positivity))
    (add_le_add j (mul_le_mul_of_nonneg_left e (by positivity)))

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.armOutput_apply
#print axioms LengthGrowth.TwoEnds.armOutput_bound
