import LengthGrowth.TwoEnds.CoefficientClass

/-! # Exponential comparison after an additional spatial cutoff and a primitive weight -/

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

variable {f g : ℝ → ℝ → ℝ}

def Tail (f : ℝ → ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ A, 1 ≤ A → ∀ x ∈ Icc 0 A, |f A x| ≤ C * damp A

def raised (f : ℝ → ℝ → ℝ) (A x : ℝ) := boost x * f A x

theorem Small.tail (h : Small f) : Tail f := by
  obtain ⟨C,c,p⟩ := h
  exact ⟨C,c,fun A hA x hx => (p A hA x hx).trans
    (mul_le_mul_of_nonneg_left (fast_le (zero_le_one.trans hA)) c.le)⟩

theorem Small.raised (h : Small f) : Tail (Cut.raised f) := by
  obtain ⟨C,c,p⟩ := h
  refine ⟨C,c,fun A hA x hx => ?_⟩
  rw [Cut.raised,abs_mul,abs_of_pos (boost_pos _)]
  refine (mul_le_mul_of_nonneg_left (p A hA x hx) (boost_pos x).le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (boost_fast hx.2) c.le

theorem clipped_estimates (h : Matching.Front a) (k : ContDiff ℝ 1 F)
    (z : F (limitState a.w) = 0) :
    Small (fun A x => coeff a F A x - clipped a F A x) ∧
    Bounded (raised (clipped a F)) := by
  obtain ⟨_,⟨C,c,p⟩,D,d,q⟩ := observable h k
  simp only [z,sub_zero] at q
  refine ⟨⟨C+D,by positivity,fun A hA x hx => ?_⟩,⟨D,d,fun A hA x hx => ?_⟩⟩
  · have b := (core_coeff_tail d.le q hA hx.1).trans
      (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by linarith [hx.1])))
    rw [add_mul]
    exact (abs_sub_le _ (full a F x) _).trans (add_le_add (p A hA x hx) b)
  · rw [raised,clipped,abs_mul,abs_of_pos (boost_pos _),abs_mul,abs_of_nonneg (core_nonneg _ _)]
    refine (mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (abs_nonneg _) (core_le_one _ _)).trans
      (q x hx.1)) (boost_pos _).le).trans ?_
    rw [mul_left_comm,boost,← Real.exp_add]
    exact mul_le_of_le_one_right d.le (Real.exp_le_one_iff.mpr (by linarith [hx.1]))

end Cut

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Cut.Small.raised
#print axioms LengthGrowth.TwoEnds.Cut.clipped_estimates
