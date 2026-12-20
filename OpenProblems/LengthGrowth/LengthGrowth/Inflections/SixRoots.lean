import LengthGrowth.Inflections.PeriodicZeros
import LengthGrowth.ActualFlow.LoopSpace

/-! # The reflected curvature has exactly six zeros, including the two central points -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Inflections
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront

open LengthGrowth.RotatingFront.Rows
open LengthGrowth.RotatingFront.Rows.Join

variable {f g : ℝ → ℝ}

theorem Single.half_count (h : Single f g 1) : (zeros (arcReflect f) 0 2).ncard = 3 := by
  obtain ⟨s,i,_,r⟩ := h.other
  rw [Set.ncard_eq_three]
  refine ⟨0,s,2-s,i.1.ne,by linarith [i.2],by linarith [i.2],?_⟩
  ext x
  simp only [zeros,Set.mem_ofPred,mem_Ico,Set.mem_insert_iff,Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨u,v⟩,e⟩
    rcases le_total x 1 with b|b
    · rw [arcReflect_eq _ ⟨u,b⟩] at e
      exact ((r _ ⟨u,b⟩).mp e).imp_right Or.inl
    have y : 2-x ∈ Icc (0:ℝ) 1 := ⟨by linarith,by linarith⟩
    rw [← arcReflect_one h.start,arcReflect_eq _ y] at e
    rcases (r _ y).mp e with d|d
    · linarith
    exact Or.inr (Or.inr (by linarith))
  have z : arcReflect f s = 0 := by
    rw [arcReflect_eq _ ⟨i.1.le,i.2.le⟩]
    exact (r s ⟨i.1.le,i.2.le⟩).mpr (Or.inr rfl)
  rintro (rfl|rfl|rfl)
  · exact ⟨⟨le_rfl,by norm_num⟩,(arcReflect_eq _ (by norm_num)).trans h.start⟩
  · exact ⟨⟨i.1.le,by linarith [i.2]⟩,z⟩
  exact ⟨⟨by linarith [i.2],by linarith [i.1]⟩,(arcReflect_one h.start s).trans z⟩

theorem Single.reflected_count (h : Single f g 1) (a : ℝ) :
    (zeros (arcReflect f) a 4).ncard = 6 :=
  (zero_count (by norm_num) (arcReflect_periodic f) a 0).trans
    (double_count (arcReflect_two f) h.half_count)

end LengthGrowth.Inflections

#print axioms LengthGrowth.Inflections.Single.reflected_count
