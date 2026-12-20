import LengthGrowth.Inflections.FirstReturn

/-! # The zero of the affine derivative weight separates the three possible crossings -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Inflections
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront

open Barrier Real

variable {a : Profile} {f g : ℝ → ℝ} {L δ ε : ℝ}

def Cut (δ : ℝ) : Prop :=
  0 < δ ∧ δ < 48 ∧ ∃ t, Barrier.clock t = δ ∧ draw alpha t = 0

theorem cut_exists : ∃ δ, Cut δ := by
  have j : Continuous (draw alpha) := by
    simp_rw [funext alpha_formula]
    fun_prop
  have d : draw alpha 0 < 0 := by norm_num [alpha_formula]
  have p : 0 < draw alpha π := by norm_num [alpha_formula]
  obtain ⟨t,_,e⟩ := intermediate_value_Icc pi_pos.le j.continuousOn
    (show (0:ℝ) ∈ Icc (draw alpha 0) (draw alpha π) from ⟨d.le,p.le⟩)
  refine ⟨Barrier.clock t,?_,?_,t,rfl,e⟩
  · rw [← clock_zero]
    exact lt_of_not_ge (fun h => by linarith only [alpha_order h,d,e])
  rw [← clock_stop]
  exact lt_of_not_ge (fun h => by linarith only [alpha_order h,p,e])

theorem Cut.down (d : Cut δ) (o : OrderedZeros f g L) {x : ℝ}
    (i : x ∈ Icc 0 L) (e : f x = 0) (h : x ≤ δ) : g x < 0 := by
  obtain ⟨v,j,a⟩ := d.2.2
  obtain ⟨t,r,b⟩ := o x i e
  have s := alpha_order (show Barrier.clock t ≤ Barrier.clock v by rwa [r,j])
  rw [a] at s
  exact lt_of_not_ge fun m => (mul_nonpos_of_nonpos_of_nonneg s m).not_gt b

theorem Clear.ordered (h : Clear a) (l : 48 ≤ L)
    (w : ∀ s ∈ Icc 0 L, |f s - a.k s| ≤ 1/100)
    (j : ∀ s ∈ Icc (0:ℝ) 48, |g s - a.p s| ≤ 1/100) :
    OrderedZeros f g L ∧ 0 < f L := by
  have v (x) (i : x ∈ Icc (48:ℝ) L) : 0 < f x := by
    linarith [(abs_le.mp (w x ⟨by linarith [i.1],i.2⟩)).1,h.tail x i.1]
  refine ⟨?_,v _ (right_mem_Icc.mpr l)⟩
  intro x i e
  have ix : x ∈ Icc (0:ℝ) 48 := ⟨i.1,le_of_not_gt fun r => (v x ⟨r.le,i.2⟩).ne' e⟩
  exact h.near_zero (w _ i) (j _ ix) e ix

end LengthGrowth.Inflections

#print axioms LengthGrowth.Inflections.cut_exists
#print axioms LengthGrowth.Inflections.Cut.down
#print axioms LengthGrowth.Inflections.Clear.ordered
