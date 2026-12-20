import LengthGrowth.Inflections.SlopeGap

/-! # One certified profile with three uniformly transverse zeros under all small asymmetric perturbations -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Inflections
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront

open Barrier Real

variable {a : Profile} {f g : ℝ → ℝ} {L δ ε : ℝ}

def RobustThree (a : Profile) : Prop :=
  ∀ {M L : ℝ}, 48 ≤ M → 48 ≤ L → ∀ f g : ℝ → ℝ,
    (∀ s, HasDerivAt f (g s) s) →
    (∀ s ∈ Icc (-M) L, |f s - a.k s| ≤ 1/100) →
    (∀ s ∈ Icc (-48:ℝ) 48, |g s - a.p s| ≤ 1/100) →
    Three f g (-M) L ∧
      ∀ s ∈ Icc (-M) L, f s = 0 → |s| < 48 ∧ 9/800 < |deriv f s|

theorem Clear.robust (h : Clear a) (ha : Matching.Front a) : RobustThree a := by
  intro M L m l f g u w j
  refine ⟨h.two_sides ha m l u w j,fun s i e => ?_⟩
  rw [(u s).deriv]
  exact h.transverse ha (by simpa only [e,zero_sub,abs_neg] using w s i) (j s)

theorem robust_three : ∃ a : Profile, Matching.Front a ∧ Clear a ∧ RobustThree a := by
  obtain ⟨a,p,c⟩ := clear_profile
  exact ⟨a,p,c,c.robust p⟩

end LengthGrowth.Inflections

#print axioms LengthGrowth.Inflections.Clear.robust
#print axioms LengthGrowth.Inflections.robust_three
