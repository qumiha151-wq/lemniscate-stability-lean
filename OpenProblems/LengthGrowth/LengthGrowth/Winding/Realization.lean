import LengthGrowth.Winding.Evolution
import LengthGrowth.Winding.Oscillation
import LengthGrowth.ActualFlow.PureCurve

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Winding
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows
open LengthGrowth.RotatingFront.Rows.Join
open MeasureTheory

variable {a : Profile} {C R B η : ℝ} {l : ℝ → ℝ} {W : ℝ → Fin 5 → ℝ → ℝ} {Q : ℝ → ℝ → ℝ}

open Complex

def position (X Y : ℝ → ℝ → ℝ) (t z : ℝ) : ℂ := ↑(X t z) + ↑(Y t z)*I

def tangent (l : ℝ → ℝ) (W : LoopData) (t z : ℝ) := spin (arcTheta l W t z)

def segment (l : ℝ → ℝ) (W : LoopData) := position (arcX l W) (arcY l W)

def whole (l : ℝ → ℝ) (W : LoopData) := position (loopX l W) (loopY l W)

theorem labels_change {Z : ℝ → ℝ → ℝ} (h : Labels Z) {t : ℝ} (ht : 0 ≤ t) :
    Change (Z t) := by
  refine ⟨(contDiff_infty_iff_deriv.mp (h.smooth t ht)).2.continuous,h.derivative ht,?_⟩
  simpa only [zero_add] using h.shift t ht 0

namespace Evolution
variable (h : Evolution a C R B η l W Q)
include h

theorem approximate {t : ℝ} (ht : 0 ≤ t) :
    Approximation a.k (body a) C (l t) (B*Real.exp (-η*t))
      (W t 0) (segment l W t) (tangent l W t) := by
  have u := h.flow
  refine ⟨⟨zero_lt_one.trans_le (u.lower t),?_,fun z => spin_norm _,?_,?_⟩,
    h.profile_end,u.weak.c₀.uncurry_left t,fun _ => rfl,h.bound t ht⟩
  · simp [segment,position,arcX,arcY]
  · intro z
    apply ((u.arcX_z t z).ofReal_comp.add
      ((u.arcY_z t z).ofReal_comp.mul_const I)).congr_deriv
    unfold tangent spin
    rw [Complex.exp_mul_I]
    push_cast
    ring
  · intro z
    apply (((u.arcTheta_z t z).ofReal_comp.mul_const I).cexp).congr_deriv
    unfold tangent spin
    push_cast
    ring

theorem copies {t : ℝ} (ht : 0 < t) :
    Copies (segment l W t) (whole l W t) := by
  have a₀ : arcX l W t 0 = 0 := by simp [arcX]
  have b₀ : arcY l W t 0 = 0 := by simp [arcY]
  have a₁ := h.flow.arc_closed ht.le
  have cx := (h.flow.loopX_smooth ht).continuous
  have cy := (h.flow.loopY_smooth ht).continuous
  refine ⟨(h.approximate ht.le).toArc.cont,?_,?_,?_,?_⟩
  · unfold whole position
    exact (continuous_ofReal.comp cx).add
      ((continuous_ofReal.comp cy).mul continuous_const)
  · intro z hz
    rw [whole,segment,position,position,loopX,loopY,arcFold_eq _ _ hz,arcMirror_eq _ _ hz]
  · intro z hz
    rw [whole,segment,position,position,loopX,loopY,arcFold_upper (fun _ => a₀)
      (fun _ => a₁) hz,arcMirror_upper (fun _ => b₀) (by simp) hz]
    simp
    ring
  · intro z
    simp [whole,position,loopX,loopY,arcFold_two,arcMirror_two]

end Evolution

end LengthGrowth.Winding
#print axioms LengthGrowth.Winding.labels_change
#print axioms LengthGrowth.Winding.Evolution.approximate
#print axioms LengthGrowth.Winding.Evolution.copies
