import LengthGrowth.TwoEnds.TruncationGerm

/-! # Signed residual and exact time derivative of the joined reference profile -/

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

def lineMotion (a : Profile) (m l x : ℝ) :=
  if 0 ≤ x then motion a l x else -motion a m (-x)

def lineError (a : Profile) (m l x : ℝ) :=
  anchoredB (joinedCut a m l) x - lineMotion a m l x

theorem line_motion {t : ℝ} (ht : 0 < t)
    (hm : 1 ≤ lengthAt m a.w t) (hl : 1 ≤ lengthAt l a.w t) (x : ℝ) :
    HasDerivAt (fun r => joinedCut a (lengthAt m a.w r) (lengthAt l a.w r) x)
      (lineMotion a (lengthAt m a.w t) (lengthAt l a.w t) x) t := by
  by_cases hx : 0 ≤ x
  · simp only [lineMotion,joinedCut,if_pos hx]
    exact motion_deriv a ht hl x
  · simp only [lineMotion,joinedCut,if_neg hx]
    exact (motion_deriv a ht hm (-x)).neg

theorem line_right (h : Matching.Front a) (hm : 1 ≤ m) (hl : 1 ≤ l) (hs : 0 ≤ s) :
    lineError a m l s = remainder a l s := by
  rw [lineError,(agree_pos h hm hl).curvature hs,lineMotion,if_pos hs,remainder]

theorem line_left (h : Matching.Front a) (hm : 1 ≤ m) (hl : 1 ≤ l) (hs : 0 ≤ s) :
    lineError a m l (-s) = -remainder a m s := by
  have b := reverse_B (joinedCut a m l) s
  rw [reverse_cut h hm hl,(agree_pos h hl hm).curvature hs] at b
  have c : lineMotion a m l (-s) = -motion a m s := by
    rcases hs.eq_or_lt with e|e
    · subst s
      simp [lineMotion,motion,Join.rate]
    · simp [lineMotion,not_le.mpr e]
  rw [lineError,c,remainder,b]
  ring

theorem signed_speed (h : Matching.Front a) (hm : 1 ≤ m) (hl : 1 ≤ l) :
    anchoredG (joinedCut a m l) l + a.w = speedError a l ∧
    anchoredG (joinedCut a m l) (-m) - a.w = -speedError a m := by
  have b := reverse_G (joinedCut a m l) m
  rw [reverse_cut h hm hl,(agree_pos h hl hm).drift (by linarith)] at b
  rw [(agree_pos h hm hl).drift (by linarith : 0 ≤ l),speedError,speedError,b]
  exact ⟨rfl,by ring⟩

end Cut

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Cut.line_motion
#print axioms LengthGrowth.TwoEnds.Cut.line_right
#print axioms LengthGrowth.TwoEnds.Cut.line_left
#print axioms LengthGrowth.TwoEnds.Cut.signed_speed
