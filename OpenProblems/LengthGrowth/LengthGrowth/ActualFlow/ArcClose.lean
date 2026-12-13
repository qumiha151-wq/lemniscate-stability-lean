import LengthGrowth.ActualFlow.ArcRates

/-! Closure is propagated on a single arc. The integrating factor
argument only needs continuity of the position at the initial time. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Quarter Matching
open Edge Corrector

variable {a T : ℝ} {n : ℕ} {i j k m : Bool} {f g : ℝ → ℝ → ℝ}

variable {W : ℝ → Fin 5 → ℝ → ℝ} {Q : ℝ → ℝ → ℝ} {R ω : ℝ} {l : ℝ → ℝ}

variable {t z : ℝ}

theorem arc_decay {u : ℝ → ℝ} (hc : Continuous u)
    (hd : ∀ r, 0 < r → HasDerivAt u (-u r/2) r) (ht : 0 ≤ t) :
    Real.exp (t/2) * u t = u 0 := by
  have he : Continuous (fun r => Real.exp (r/2) * u r) := by fun_prop
  have hv : ∀ r ∈ Ioo 0 t,
      HasDerivAt (fun s => Real.exp (s/2) * u s) 0 r := by
    intro r hr
    apply ((((hasDerivAt_id' r).div_const 2).exp).mul (hd r hr.1)).congr_deriv
    ring
  have ha := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht he.continuousOn
    (f' := fun _ => (0:ℝ)) hv (intervalIntegrable_const)
  simpa using (sub_eq_zero.mp (show Real.exp (t/2)*u t - Real.exp ((0:ℝ)/2)*u 0 = 0 by
    simpa using ha.symm))

namespace UnitFlow

variable (h : UnitFlow R ω l W Q)
include h

theorem arcX_time (ht : 0 < t) (hz : z ∈ Icc (0:ℝ) 1) :
    HasDerivAt (fun r => arcX l W r z) (arcDX l W t z) t := by
  refine arc_balance (g := fun r y => arcSpeed l W r * Real.cos (arcTheta l W r y) +
    l r * (-Real.sin (arcTheta l W r y) * arcTurn l W r y))
    h.arc_cos ?_ (fun r hr y hy => (h.arcSpeed_law hr).mul (h.arcTheta_time hr hy).cos)
    ht (fun y hy => h.arcDX_z ht hy) (left_mem_Icc.mpr zero_le_one) ?_ hz
  · intro a T ha hu
    have hs := Real.continuous_sin.comp h.arcTheta_cont
    have hc := Real.continuous_cos.comp h.arcTheta_cont
    exact ((h.arcSpeed_cont.comp continuous_fst).mul hc).continuousOn.add
      ((h.length.comp continuous_fst).continuousOn.mul
        (hs.neg.continuousOn.mul (h.arcTurn_cont ha hu)))
  · simp [arcDX,h.arcF_zero ht,h.arcA_zero ht,arcX]

theorem arcY_time (ht : 0 < t) (hz : z ∈ Icc (0:ℝ) 1) :
    HasDerivAt (fun r => arcY l W r z) (arcDY l W t z) t := by
  refine arc_balance (g := fun r y => arcSpeed l W r * Real.sin (arcTheta l W r y) +
    l r * (Real.cos (arcTheta l W r y) * arcTurn l W r y))
    h.arc_sin ?_ (fun r hr y hy => (h.arcSpeed_law hr).mul (h.arcTheta_time hr hy).sin)
    ht (fun y hy => h.arcDY_z ht hy) (left_mem_Icc.mpr zero_le_one) ?_ hz
  · intro a T ha hu
    have hs := Real.continuous_sin.comp h.arcTheta_cont
    have hc := Real.continuous_cos.comp h.arcTheta_cont
    exact ((h.arcSpeed_cont.comp continuous_fst).mul hs).continuousOn.add
      ((h.length.comp continuous_fst).continuousOn.mul
        (hc.continuousOn.mul (h.arcTurn_cont ha hu)))
  · simp [arcDY,h.arcF_zero ht,h.arcA_zero ht,arcY]

theorem arc_closed (ht : 0 ≤ t) : arcX l W t 1 = 0 := by
  have hd : ∀ r, 0 < r → HasDerivAt (fun s => arcX l W s 1) (-arcX l W r 1/2) r := by
    intro r hr
    apply (h.arcX_time hr (right_mem_Icc.mpr zero_le_one)).congr_deriv
    simp [arcDX,arcTheta_one,h.arcA_one hr,neg_div]
  have he := arc_decay (h.arcX_cont.uncurry_right 1) hd ht
  rw [h.arcX_start] at he
  exact (mul_eq_zero.mp he).resolve_left (Real.exp_pos _).ne'

end UnitFlow

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.UnitFlow.arc_closed
#print axioms LengthGrowth.RotatingFront.Rows.Join.UnitFlow.arcY_time
