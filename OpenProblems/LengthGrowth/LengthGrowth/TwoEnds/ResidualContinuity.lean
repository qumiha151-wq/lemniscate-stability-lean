import LengthGrowth.TwoEnds.ClosedInputs

/-! # Continuity and exact support of the two independent inhomogeneities -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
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

variable {i : ℝ}

def staticField (a : Profile) (l t x : ℝ) := Cut.remainder a (lengthAt l a.w t) x

def staticRate (a : Profile) (l t : ℝ) := -speedError a (lengthAt l a.w t)

theorem static_out (h : Matching.Front a) (hl : 1 ≤ l) (t x : ℝ)
    (b : lengthAt l a.w t ≤ x) : staticField a l t x = 0 := by
  have hw : 0 ≤ a.w := by linarith [h.freq.1]
  have k (t : ℝ) := hl.trans (length_min hw l t)
  have e := base_supported a k t x b
  have j := rate_out (k t) 1 (.inr (show 3*lengthAt l a.w t/4 ≤ 4*x by linarith [k t]))
  rw [baseForce,j,mul_zero,zero_mul,add_zero] at e
  rw [staticField,Cut.remainder,anchoredB_agrees (mixed_truncated h (k t)).1,
    e,motion,j,zero_mul,zero_mul,sub_zero]

theorem static_field_cont (h : Matching.Front a) (hl : 1 ≤ l) :
    Continuous (Function.uncurry (staticField a l)) := by
  have hw : 0 ≤ a.w := by linarith [h.freq.1]
  have k (t : ℝ) := hl.trans (length_min hw l t)
  have r : Continuous (fun z : ℝ × ℝ => Join.rate (lengthAt l a.w z.1) 1 (4*z.2)) :=
    (rate_cont (length_cont l a.w) k 1).comp (continuous_fst.prodMk (continuous_const.mul continuous_snd))
  refine ((truncated_B_cont a (length_cont l a.w) k).sub
    ((r.mul ((a.smooth.1.continuous.comp continuous_snd).sub (continuous_const (y := (1:ℝ))))).mul
    (continuous_const (y := a.w)))).congr ?_
  intro z
  simp only [Pi.sub_apply,Pi.mul_apply,Function.uncurry,staticField,Cut.remainder,motion,Function.comp_apply,
    anchoredB_agrees (mixed_truncated h (k z.1)).1]

theorem static_rate_cont (h : Matching.Front a) (hl : 1 ≤ l) : Continuous (staticRate a l) := by
  have hw : 0 ≤ a.w := by linarith [h.freq.1]
  have k (t : ℝ) := hl.trans (length_min hw l t)
  have c := length_cont l a.w
  refine (((truncated_G_cont a c k).comp (continuous_id.prodMk c)).add
    (continuous_const (y := a.w))).neg.congr ?_
  intro t
  simp [staticRate,speedError,anchoredG,(mixed_truncated h (k t)).1]

end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.static_out
#print axioms LengthGrowth.TwoEnds.Motion.static_field_cont
#print axioms LengthGrowth.TwoEnds.Motion.static_rate_cont
