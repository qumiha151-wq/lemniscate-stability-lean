import LengthGrowth.ActualFlow.ArcBalance
import LengthGrowth.ActualFlow.ArcVel

/-! Angular velocity and the two Cartesian components. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Quarter Matching
open Edge Corrector

variable {a T : ℝ} {n : ℕ} {i j k m : Bool} {f g : ℝ → ℝ → ℝ}

variable {W : ℝ → Fin 5 → ℝ → ℝ} {Q : ℝ → ℝ → ℝ} {R ω : ℝ} {l : ℝ → ℝ}

variable {t z : ℝ}

def arcDX (l : ℝ → ℝ) (W : ℝ → Fin 5 → ℝ → ℝ) (t z : ℝ) :=
  arcF l W t z * Real.sin (arcTheta l W t z) + arcA l W t z * Real.cos (arcTheta l W t z)
    - arcX l W t z / 2

def arcDY (l : ℝ → ℝ) (W : ℝ → Fin 5 → ℝ → ℝ) (t z : ℝ) :=
  -arcF l W t z * Real.cos (arcTheta l W t z) + arcA l W t z * Real.sin (arcTheta l W t z)
    - arcY l W t z / 2

namespace UnitFlow

variable (h : UnitFlow R ω l W Q)
include h

theorem arcTheta_time (ht : 0 < t) (hz : z ∈ Icc (0:ℝ) 1) :
    HasDerivAt (fun r => arcTheta l W r z) (arcTurn l W t z) t := by
  refine arc_balance (g := fun r y => arcSpeed l W r * W r 0 y + l r * stripRhs l W r y)
    h.arc_density ?_ (fun r hr y hy => (h.arcSpeed_law hr).mul (h.strip_classical hr hy))
    ht (fun y hy => h.arcTurn_deriv ht hy) (right_mem_Icc.mpr zero_le_one)
    (h.arcTurn_one ht) hz
  intro a T ha hu
  have hc : Continuous (fun x : ℝ × ℝ => W x.1 0 x.2) := h.weak.c₀
  exact ((h.arcSpeed_cont.comp continuous_fst).mul hc).continuousOn.add
    ((h.length.comp continuous_fst).continuousOn.mul (h.classical_cont ha hu))

theorem arcDX_z (ht : 0 < t) (hz : z ∈ Icc (0:ℝ) 1) :
    HasDerivWithinAt (arcDX l W t)
      (arcSpeed l W t * Real.cos (arcTheta l W t z) +
       l t * (-Real.sin (arcTheta l W t z) * arcTurn l W t z)) (Icc 0 1) z := by
  have hd := h.arcTheta_z t z
  apply ((((h.arcF_deriv ht hz).mul hd.sin.hasDerivWithinAt).add
    ((h.arcA_deriv ht hz).mul hd.cos.hasDerivWithinAt)).sub
    ((h.arcX_z t z).div_const 2).hasDerivWithinAt).congr_deriv
  unfold arcSpeed
  ring

theorem arcDY_z (ht : 0 < t) (hz : z ∈ Icc (0:ℝ) 1) :
    HasDerivWithinAt (arcDY l W t)
      (arcSpeed l W t * Real.sin (arcTheta l W t z) +
       l t * (Real.cos (arcTheta l W t z) * arcTurn l W t z)) (Icc 0 1) z := by
  have hd := h.arcTheta_z t z
  apply ((((h.arcF_deriv ht hz).neg.mul hd.cos.hasDerivWithinAt).add
    ((h.arcA_deriv ht hz).mul hd.sin.hasDerivWithinAt)).sub
    ((h.arcY_z t z).div_const 2).hasDerivWithinAt).congr_deriv
  simp only [Pi.neg_apply,arcSpeed]
  ring

end UnitFlow

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.UnitFlow.arcTheta_time
#print axioms LengthGrowth.RotatingFront.Rows.Join.UnitFlow.arcDY_z
