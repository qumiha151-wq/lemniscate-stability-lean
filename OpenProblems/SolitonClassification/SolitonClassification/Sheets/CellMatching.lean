import SolitonClassification.Sheets.CrossingLabel
import SolitonClassification.Sheets.ReturnOscillator

/-! # Complete matching of leading sheets, including cell edges -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Sheets
open Cycles Cycles.Discrete Reflection SlowStress Mirror

def Matches (r a b : ℝ) : Prop := M b=M a ∧ travel b+r*(cycle*γ)=travel a

theorem match_zero (a b : ℝ) : Matches 0 a b ↔ b=a := by
  simp [Matches,travel_strict.injective.eq_iff]
  exact fun h => congrArg M h

theorem opposite_wave (a : ℝ) :
    M (-a-span)=M a ∧ V (-a-span)= -V a := by
  have r := half_motion (-a-span)
  rw [←show span=cycle/2 from rfl,sub_add_cancel,(origin_symmetry a).1,
    (origin_symmetry a).2] at r
  exact ⟨by linarith [r.1],by linarith [r.2]⟩

theorem label_integer {r : ℝ} {j : ℤ} (i : r∈Ioo (0:ℝ) 1)
    (h : r+j∈Icc (0:ℝ) 1) : j=0 := by
  have a : (-1:ℝ)<j := by linarith [h.1,i.2]
  have b : (j:ℝ)<1 := by linarith [h.2,i.1]
  have x : -1<j := by exact_mod_cast a
  have y : j<1 := by exact_mod_cast b
  omega

theorem match_in_cell {a r : ℝ} (h : a∈Icc (-crest) crest) (i : r∈Ioo (0:ℝ) 1)
    (b : ℝ) : Matches r a b ↔ label a=r ∧ b= -a-span := by
  constructor
  · rintro ⟨v,e⟩
    rcases phase_options v with ⟨j,t⟩|⟨j,t⟩
    · rw [t,travel_shift] at e
      have u : r+j=0 := mul_right_cancel₀ advance_positive.ne' (by rw [zero_mul,add_mul];linarith)
      have z := label_integer (j:=j) i (by rw [u];norm_num)
      rw [z,Int.cast_zero,add_zero] at u
      exact (i.1.ne' u).elim
    · rw [t,travel_shift,travel_other] at e
      have u : label a=r+j := (label_eq _ _).mpr (by linarith)
      have z := label_integer (j:=j) i (by
        rw [←u,mem_Icc,←label_range.1,←label_range.2]
        exact ⟨label_strict.monotone h.1,label_strict.monotone h.2⟩)
      simp only [z,Int.cast_zero,zero_mul,add_zero] at u t
      exact ⟨u,t⟩
  · rintro ⟨v,rfl⟩
    refine ⟨(opposite_wave a).1,?_⟩
    rw [travel_other]
    linarith [(label_eq a r).mp v]

end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.match_zero
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.match_in_cell
