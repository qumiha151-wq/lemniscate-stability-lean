import LengthGrowth.TwoEnds.MaterialSmooth
import LengthGrowth.ActualFlow.SmoothRestart

/-! # Move the initial slice into the joint smoothness region -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 420000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows
open Join Quarter Cut Closing
open Real
open LengthGrowth.Inflections
namespace Motion

variable {a : Profile} {R m l w A B C η s t : ℝ} {n : ℤ}
variable {u v : ℝ → ℝ} {d : LowJet}

variable {L : ℝ → ℝ}

variable {x y : Sources}

namespace Neumann


variable {j : ℤ}

variable {X Y θ K P S V : ℝ → ℝ → ℝ}

theorem Material.after_one (h : Material j X Y θ K P S V) :
    Material j (afterOne X) (afterOne Y) (afterOne θ) (afterOne K)
      (afterOne P) (afterOne S) (afterOne V) := by
  have hp (t : ℝ) (ht : 0 ≤ t) : 0 ≤ t+1 := add_nonneg ht zero_le_one
  refine ⟨fun t ht => h.closed _ (hp t ht),fun t ht => h.turn _ (hp t ht),
    fun t ht => h.smooth _ (hp t ht),fun t ht => h.immersed _ (hp t ht),
    fun t ht => h.tangent _ (hp t ht),fun t ht => h.curvature _ (hp t ht),
    fun t ht => h.first _ (hp t ht),fun t ht => h.second _ (hp t ht),?_⟩
  intro t ht z
  obtain ⟨dx,dy⟩ := h.velocity _ (hp t ht) z
  have hd := (hasDerivAt_id' t).add_const 1
  simpa only [afterOne,Function.comp_def,mul_one] using
    And.intro (dx.comp t hd) (dy.comp t hd)


structure SmoothFlow (j : ℤ) (X Y θ K P S V : ℝ → ℝ → ℝ) : Prop extends
    Material j X Y θ K P S V where
  joint : ∀ p : ℝ × ℝ, 0 ≤ p.1 →
    ContDiffAt ℝ ∞ (Function.uncurry X) p ∧ ContDiffAt ℝ ∞ (Function.uncurry Y) p

namespace Data
variable (M : Data) {Z : ℝ → ℝ → ℝ}

theorem Transported.smooth_flow (h : M.Transported j Z) :
    SmoothFlow j (afterOne (M.mx Z)) (afterOne (M.my Z)) (afterOne (M.mθ j Z))
      (afterOne (M.mkappa Z)) (afterOne (M.mp Z)) (afterOne (M.ms Z)) (afterOne (M.mv Z)) := by
  have f := h.material M
  obtain ⟨p,q⟩ := f.joint_smooth (h.futureX M) (h.futureY M) (h.futureSpeed M)
  exact ⟨f.after_one,fun z hz => ⟨after_one_smooth p z hz,after_one_smooth q z hz⟩⟩

end Data
end Neumann
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Neumann.Data.Transported.smooth_flow
