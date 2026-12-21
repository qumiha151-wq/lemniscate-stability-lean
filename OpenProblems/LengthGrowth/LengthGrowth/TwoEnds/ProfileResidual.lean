import LengthGrowth.TwoEnds.ClippedTail
import LengthGrowth.ActualFlow.ScaleTime
import LengthGrowth.ActualFlow.ScaleBoundary

/-! # Residual at the prescribed reference speed, including the anchored primitive -/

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

variable {F : (Fin 4 → ℝ) → ℝ}

def motion (a : Profile) (A x : ℝ) :=
  Join.rate A 1 (4*x) * (a.k x-1) * a.w

def remainder (a : Profile) (A x : ℝ) :=
  anchoredB (truncated a A) x - motion a A x

def speedError (a : Profile) (A : ℝ) :=
  anchoredG (truncated a A) A + a.w

theorem motion_deriv (a : Profile) {t : ℝ} (ht : 0 < t) (hL : 1 ≤ lengthAt l a.w t) (x : ℝ) :
    HasDerivAt (fun r => truncated a (lengthAt l a.w r) x) (motion a (lengthAt l a.w t) x) t :=
  (truncated_length_deriv a hL x).comp t (length_deriv l a.w ht)

theorem speed_small (h : Matching.Front a) :
    ∃ C : ℝ, 0 < C ∧ ∀ A : ℝ, 1 ≤ A → |speedError a A| ≤ C * fast A := by
  obtain ⟨M,p,e⟩ := truncated_speed h
  refine ⟨M*128,by positivity,fun A hA => ?_⟩
  rw [speedError,anchoredG,(mixed_truncated h hA).1,zero_mul,add_zero,mul_assoc]
  refine (e A hA).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (absorb A) p.le

theorem remainder_small (h : Matching.Front a) : Small (remainder a) := by
  obtain ⟨M,p,e⟩ := truncated_B h
  obtain ⟨D,d,k⟩ := truncated_rate_decay h
  refine ⟨M*128 + D*|a.w|,by positivity,fun A hA x hx => ?_⟩
  rw [remainder,anchoredB_agrees (mixed_truncated h hA).1,add_mul]
  refine (abs_sub _ _).trans (add_le_add ((e A hA x hx).trans ?_) ?_)
  · rw [mul_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left (absorb A) p.le
  · rw [motion,abs_mul,mul_right_comm D]
    exact mul_le_mul_of_nonneg_right ((k A hA x hx.1).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) d.le)) (abs_nonneg _)

theorem remainder_cont (h : Matching.Front a) (hA : 1 ≤ A) :
    Continuous (remainder a A) := by
  have u : Continuous (B (truncated a A)) :=
    (truncated_B_cont a (L := fun _ => A) continuous_const (fun _ => hA)).comp
      (continuous_const (y := (0:ℝ)) |>.prodMk continuous_id)
  have r : Continuous (fun x : ℝ => Join.rate A 1 (4*x)) :=
    (rate_cont (L := fun _ => A) continuous_const (fun _ => hA) 1).comp
      ((continuous_const (y := (0:ℝ))).prodMk (continuous_const.mul continuous_id))
  unfold remainder motion
  rw [anchoredB_agrees (mixed_truncated h hA).1]
  exact u.sub ((r.mul (a.smooth.1.continuous.sub continuous_const)).mul continuous_const)

end Cut

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Cut.motion_deriv
#print axioms LengthGrowth.TwoEnds.Cut.speed_small
#print axioms LengthGrowth.TwoEnds.Cut.remainder_small
#print axioms LengthGrowth.TwoEnds.Cut.remainder_cont
