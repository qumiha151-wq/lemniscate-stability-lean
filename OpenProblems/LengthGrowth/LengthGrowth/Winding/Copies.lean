import LengthGrowth.Winding.Distribution

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Winding
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

open Complex MeasureTheory
variable {X Y : ℝ → ℂ} {f : ℂ → ℝ}

/-- The reflection identities are pointwise, including the join points. -/
structure Copies (X Y : ℝ → ℂ) : Prop where
  original : Continuous X
  full : Continuous Y
  first : ∀ z ∈ Icc (0:ℝ) 1, Y z = X z
  second : ∀ z ∈ Icc (1:ℝ) 2, Y z = -conj (X (2-z))
  next : ∀ z, Y (z+2) = conj (Y z)

namespace Copies
variable (a : Copies X Y)
include a

theorem periodic : Function.Periodic Y 4 := by
  intro z
  rw [show z+4 = z+2+2 by ring,a.next,a.next]
  simp

theorem contains {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) :
    X z ∈ range Y ∧ -(X z) ∈ range Y := by
  refine ⟨⟨z,a.first z hz⟩,⟨2-z+2,?_⟩⟩
  rw [a.next,a.second _ (by constructor <;> linarith [hz.1,hz.2])]
  simp [show 2-(2-z) = z by ring]

theorem radius (u : ℝ) : ∃ z ∈ Icc (0:ℝ) 1, ‖Y u‖ = ‖X z‖ := by
  have p : Function.Periodic (fun z => ‖Y z‖) 2 := fun z => by simp only [a.next,norm_conj]
  obtain ⟨x,hx,h⟩ := p.exists_mem_Ico (by norm_num) u 0
  rw [zero_add] at hx
  rcases le_total x 1 with low|high
  · exact ⟨x,⟨hx.1,low⟩,h.trans (by rw [a.first _ ⟨hx.1,low⟩])⟩
  exact ⟨2-x,⟨by linarith [hx.2],by linarith⟩,h.trans (by
    rw [a.second _ ⟨high,hx.2.le⟩,norm_neg,norm_conj])⟩

theorem two (hf : Test f) :
    (∫ z in (0:ℝ)..2, f (Y z)) = (∫ z in (0:ℝ)..1, f (X z)) +
      (∫ z in (0:ℝ)..1, f (-conj (X z))) := by
  have hd : Continuous (fun z => f (Y z)) := hf.cont.comp a.full
  have low : (∫ z in (0:ℝ)..1, f (Y z)) = (∫ z in (0:ℝ)..1, f (X z)) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    exact fun z hz => by simp only [a.first z hz]
  have high : (∫ z in (1:ℝ)..2, f (Y z)) = (∫ z in (1:ℝ)..2, f (-conj (X (2-z)))) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by norm_num : (1:ℝ) ≤ 2)]
    exact fun z hz => by simp only [a.second z hz]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hd.intervalIntegrable 0 1) (hd.intervalIntegrable 1 2),low,high,
    intervalIntegral.integral_comp_sub_left (fun z => f (-conj (X z))) 2]
  norm_num

theorem four (hf : Test f) :
    (∫ z in (0:ℝ)..4, f (Y z))/4 =
      ∫ z in (0:ℝ)..1, reflect f (X z) := by
  have hd : Continuous (fun z => f (Y z)) := hf.cont.comp a.full
  have e := intervalIntegral.integral_comp_add_right (a := 0) (b := 2) (fun z => f (Y z)) 2
  rw [zero_add,show (2:ℝ)+2=4 by norm_num] at e
  simp_rw [a.next] at e
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hd.intervalIntegrable 0 2) (hd.intervalIntegrable 2 4),← e,a.two hf,a.two hf.conjugate]
  have g (v w : ℂ → ℝ) (hv : Test v) (hw : Test w) :
      (∫ z in (0:ℝ)..1, pair v w (X z)) =
        ((∫ z in (0:ℝ)..1, v (X z)) + (∫ z in (0:ℝ)..1, w (X z)))/2 := by
    have h₁ : Continuous (fun z => v (X z)) := hv.cont.comp a.original
    have h₂ : Continuous (fun z => w (X z)) := hw.cont.comp a.original
    unfold pair
    rw [intervalIntegral.integral_div,
      intervalIntegral.integral_add (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _)]
  unfold reflect
  rw [g _ _ (hf.pairwise hf.negative.conjugate) (hf.conjugate.pairwise hf.negative),
    g _ _ hf hf.negative.conjugate,g _ _ hf.conjugate hf.negative]
  simp only [map_neg,starRingEnd_self_apply]
  ring

end Copies

end LengthGrowth.Winding
#print axioms LengthGrowth.Winding.Copies.contains
#print axioms LengthGrowth.Winding.Copies.radius
#print axioms LengthGrowth.Winding.Copies.four
