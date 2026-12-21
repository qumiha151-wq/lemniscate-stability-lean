import LengthGrowth.TwoEnds.PairedInput

/-! # The three independent right sides in one ball with radius exponentially small in R -/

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

structure Base (a : Profile) (n : ℤ) (l m η A : ℝ) where
  P : ArmInput a l η A
  Q : ArmInput a m η A
  closing : ‖constraints a n m l 0‖ ≤ A

namespace Base
variable (Z : Base a n l m η A)

def input : Sources := ((Z.P.fields Z.Q,-constraints a n m l 0),Z.P.rates Z.Q)

theorem size : ‖Z.input‖ ≤ A := by
  rw [input,Prod.norm_def,Prod.norm_def,norm_neg]
  exact max_le (max_le (Z.P.fields_bound Z.Q) Z.closing) (Z.P.rates_bound Z.Q)

theorem small (e : A ≤ radius R / 2) :
    ‖Z.input.1.1‖ ≤ radius R/2 ∧ ‖Z.input.2‖ ≤ radius R/2 :=
  ⟨(Z.P.fields_bound Z.Q).trans e,(Z.P.rates_bound Z.Q).trans e⟩

end Base

theorem base_sources (h : Matching.Front a) (k : 0 < η) (j : η ≤ a.w/1024) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ R : ℝ in atTop,
      B * radius R^2 ≤ radius R/2 ∧
      ∀ l ∈ Icc (R/2) (2*R), ∀ m ∈ Icc (R/2) (2*R), ∀ n : ℤ, l-m=n*π →
        Nonempty (Base a n l m η (B * radius R^2)) := by
  obtain ⟨C,c,q⟩ := independent_arm h k j
  obtain ⟨_,_,u⟩ := sides h
  refine ⟨C+2,by positivity,?_⟩
  filter_upwards [absorb_base (C+2),eventually_ge_atTop (2:ℝ),closure_bound h]
    with R e r z
  rw [radius_sq]
  refine ⟨e,fun l p m v n i => ?_⟩
  have hl : 1 ≤ l := by linarith [p.1]
  have hm : 1 ≤ m := by linarith [v.1]
  obtain ⟨P⟩ := u l hl
  obtain ⟨Q⟩ := u m hm
  have y (x : ℝ) (hx : R/2 ≤ x) : Nonempty (ArmInput a x η ((C+2)*exp (-(1/512)*R))) := by
    obtain ⟨w⟩ := q R r x hx
    have b : C * exp (-(1/512)*R) ≤ (C+2) * exp (-(1/512)*R) := by gcongr; linarith
    exact ⟨w.g,w.b,w.field,w.rate,w.g_size.trans b,w.b_size.trans b⟩
  obtain ⟨J⟩ := y l p.1
  obtain ⟨K⟩ := y m v.1
  refine ⟨J,K,?_⟩
  rw [Closing.initial n h hm hl P.diff Q.diff,norm_neg]
  exact (z m v l p n i).trans
    (mul_le_mul (by linarith) (exp_le_exp.mpr (by linarith)) (exp_pos _).le (by positivity))

end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Base.size
#print axioms LengthGrowth.TwoEnds.Motion.base_sources
