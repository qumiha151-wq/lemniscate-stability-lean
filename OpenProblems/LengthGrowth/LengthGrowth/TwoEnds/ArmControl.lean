import LengthGrowth.TwoEnds.MovingMatch

/-! # One bound for all high derivatives, the rate and the continuous low trace -/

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

def armBound (B : ℝ) : ℝ :=
  armFactor c r + 4 * bound * (B + (‖r.Q‖ + (1 + |η|) * ‖r.P‖))

theorem armBound_nonneg {B : ℝ} (hb : 0 ≤ B) : 0 ≤ armBound c r B := by
  have h := bound_nonneg
  have k := armFactor_nonneg c r
  unfold armBound
  positivity

theorem arm_estimate {B : ℝ} (hb : ∀ t, ‖c.U t‖ ≤ B)
    (hl : 1 ≤ l) (hw : 0 ≤ a.w) (g : Loads) :
    Estimate (armOutput c r P Q g) (armBound c r B * ‖g‖) := by
  obtain ⟨U,hU,hn,he⟩ := P.traced (fun t => hl.trans (length_min hw _ t))
    (c.trace (centerLoads P Q g)) (r.trace (endLoad P g))
  refine ⟨U,hU,he,fun t i => ?_⟩
  rw [armBound,add_mul,mul_assoc (4 * bound),add_mul B]
  refine add_le_add (armOutput_bound c r P Q hl g i) ((hn t).trans ?_)
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) bound_nonneg)
  exact add_le_add ((on_input (c.U t) (centerLoads_norm P Q g)).trans
    (mul_le_mul_of_nonneg_right (hb t) (norm_nonneg _)))
    ((on_input (r.U t) (endLoad_norm P g)).trans
      (mul_le_mul_of_nonneg_right (r.bound t) (norm_nonneg _)))

theorem arm_regular (h : Matching.Front a) (hl : 5 ≤ l) (hw : 0 ≤ a.w) (g : Loads) :
    ArmRegular l a.w η (armOutput c r P Q g) :=
  P.regular h hl hw (c.response (centerLoads P Q g)) (r.eq (endLoad P g))

theorem arm_origin (hl : 5 ≤ l) (hw : 0 ≤ a.w) (g : Loads) :
    ∀ᵐ t ∂half, ∀ i, boundary (sectionJet (armOutput c r P Q g).1 t) i =
      boundary (c.P (centerLoads P Q g) t).val i :=
  P.origin _ (r.P (endLoad P g)) (fun t => hl.trans (length_min hw _ t))

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.arm_estimate
#print axioms LengthGrowth.TwoEnds.arm_regular
#print axioms LengthGrowth.TwoEnds.arm_origin
