import LengthGrowth.TwoEnds.IntervalResidual
import LengthGrowth.TwoEnds.SmoothArc

/-! # Locality of the anchored primitive and the curvature operator on either half -/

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

variable {m : ℝ}


open Quarter
namespace Cut
variable {A s : ℝ}

open LengthGrowth.Inflections
variable {u v : ℝ → ℝ}

def Agree (u v : ℝ → ℝ) : Prop := ∀ x, 0 ≤ x → u =ᶠ[𝓝 x] v

theorem agree_pos (h : Matching.Front a) (hm : 1 ≤ m) (hl : 1 ≤ l) :
    Agree (joinedCut a m l) (truncated a l) := by
  intro x hx
  filter_upwards [lt_mem_nhds (by linarith : -(1:ℝ)/8 < x)] with y hy
  unfold joinedCut
  split
  · rfl
  next j =>
    rw [truncated,truncated,core_one hm (by linarith : -y ≤ m/8),
      core_one hl (by linarith : y ≤ l/8),(h.parity y).1]
    ring

theorem reverse_cut (h : Matching.Front a) (hm : 1 ≤ m) (hl : 1 ≤ l) :
    reverseK (joinedCut a m l) = joinedCut a l m := by
  funext x
  rcases lt_trichotomy x 0 with hx|hx|hx
  · simp [reverseK,joinedCut,not_le.mpr hx,hx.le]
  · subst x
    simp [reverseK,joinedCut,(mixed_truncated h hl).1,(mixed_truncated h hm).1]
  · simp [reverseK,joinedCut,hx.le,not_le.mpr hx]

theorem Agree.drift (p : Agree u v) (hs : 0 ≤ s) : anchoredG u s = anchoredG v s := by
  have b := p 0 le_rfl
  have e := p s hs
  unfold anchoredG G
  rw [b.eq_of_nhds,b.deriv_eq,e.eq_of_nhds,e.deriv_eq]
  congr 2
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hs]
  intro x hx
  dsimp only
  rw [(p x hx.1).eq_of_nhds,(p x hx.1).deriv_eq]

theorem Agree.curvature (p : Agree u v) (hs : 0 ≤ s) : anchoredB u s = anchoredB v s := by
  have j := p s hs
  unfold anchoredB
  rw [p.drift hs,j.eq_of_nhds,j.deriv_eq,j.deriv.deriv_eq,j.deriv.deriv.deriv.deriv_eq]

end Cut

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Cut.Agree.drift
#print axioms LengthGrowth.TwoEnds.Cut.Agree.curvature
#print axioms LengthGrowth.TwoEnds.Cut.reverse_cut
