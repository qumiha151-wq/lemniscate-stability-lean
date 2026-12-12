import LengthGrowth.ActualFlow.JoinSobolev
import LengthGrowth.ActualFlow.JoinFields

/-! Spatial regularity of the moving-interval fields and their four boundary conditions. -/

noncomputable section
open MeasureTheory Set
namespace LengthGrowth.RotatingFront.Rows.Join

def Spatial (L : ℝ → ℝ) (U : Fin 5 → Forcing) : Prop :=
  ∀ᵐ t ∂half, ∃ P : Fin 5 → ℝ → ℂ,
    (∀ i : Fin 5, MemLp (P i) 2 (volume.restrict (Ioc 0 (L t)))) ∧
    (∀ i : Fin 4, ContinuousOn (P i.castSucc) (Icc 0 (L t))) ∧
    (∀ᵐ x ∂volume.restrict (Ioc 0 (L t)), ∀ j : Fin 5, P j x = U j t x) ∧
    (∀ i : Fin 4, Segment (L t) (P i.castSucc) (P i.succ)) ∧
    P 0 0 = 0 ∧ P 2 0 = 0 ∧ P 1 (L t) = 0 ∧ P 3 (L t) = 0

variable {L : ℝ → ℝ}

theorem space_interval (R : Reflect L) (b : Localized L domain) (c : Localized L Edge.evenDomain)
    (p : Time D) (u : Time Edge.E) :
    ∀ᵐ t ∂half, ∀ᵐ x ∂volume.restrict (Ioc 0 (L t)), ∀ j : Fin 5,
      pasteRep (L t) (p t).val (u t).val j x = spaceField R b c p u j t x := by
  filter_upwards [ae_all_iff.mpr (space_formula R b c p u)] with t ht
  refine ae_all_iff.mpr fun j => ?_
  have hp := pasteRep_ae (L t) (p t).property.1 (u t).property.1
  rw [← Measure.restrict_congr_set (μ := volume) (Ioo_ae_eq_Ioc (a := 0) (b := L t))] at hp ⊢
  have sub : volume.restrict (Ioo 0 (L t)) ≤ half :=
    Measure.restrict_mono (fun _ hx => hx.1) le_rfl
  filter_upwards [hp, ae_mono sub (ht j), ae_restrict_mem measurableSet_Ioo] with x he hf hx
  exact (he j).trans (hf hx.2).symm

theorem spatial (hL : ∀ t, 1 ≤ L t) (R : Reflect L) (b : Localized L domain)
    (c : Localized L Edge.evenDomain) (p : Time D) (u : Time Edge.E) :
    Spatial L (spaceField R b c p u) := by
  unfold Spatial
  filter_upwards [space_interval R b c p u] with t ht
  have hj := pasteRep_segment (L t) (p t).property.1 (u t).property.1
  have he := pasteRep_trace (hL t) (p t).val (u t).val
  refine ⟨pasteRep (L t) (p t).val (u t).val,
    pasteRep_memLp (hL t) (p t).property.1 (u t).property.1, ?_, ht, hj,
    (he 0).1.trans (p t).property.2.1, (he 2).1.trans (p t).property.2.2, ?_, ?_⟩
  · intro i
    rw [← uIcc_of_le (zero_le_one.trans (hL t))]
    exact (hj i).cont le_rfl (zero_le_one.trans (hL t)) le_rfl
  · exact (he 1).2.trans (by rw [(u t).property.2.1, mul_zero])
  · exact (he 3).2.trans (by rw [(u t).property.2.2, mul_zero])

#print axioms space_interval
#print axioms spatial

end LengthGrowth.RotatingFront.Rows.Join
