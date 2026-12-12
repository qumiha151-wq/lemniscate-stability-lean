import LengthGrowth.ActualFlow.JoinMult
import LengthGrowth.ActualFlow.JoinRestrict

/-! Five coefficient multipliers applied to a time-dependent spatial jet. -/

noncomputable section
open MeasureTheory
namespace LengthGrowth.RotatingFront.Rows.Join

set_option maxHeartbeats 900000 in
theorem jet_mult (V : Submodule ℂ Jet) (b : ℝ → ℝ → Fin 5 → ℝ)
    (hc : ∀ i, Continuous (fun p : ℝ × ℝ => b p.1 p.2 i))
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ t x i, |b t x i| ≤ C) :
    ∃ T : Time V →L[ℂ] Forcing, ‖T‖ ≤ 5 * C ∧ ∀ p : Time V, ∀ᵐ t ∂half,
      ⇑(T p t) =ᵐ[half] fun x => ∑ i : Fin 5, (b t x i : ℂ) * (p t).val i x := by
  let M (i : Fin 5) := Classical.choice
    (mult (fun t x => b t x i) (hc i) hC (fun t x => hb t x i))
  let A (i : Fin 5) := (M i).T.comp (slice V i)
  have hn (i : Fin 5) : ‖A i‖ ≤ C :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (slice_bound V i)).trans (M i).bound)
  refine ⟨∑ i, A i, ?_, ?_⟩
  · calc
      _ ≤ ∑ i, ‖A i‖ := norm_sum_le Finset.univ A
      _ ≤ ∑ _i : Fin 5, C := Finset.sum_le_sum (fun i _ => hn i)
      _ = 5 * C := by simp
  · intro p
    have he (i : Fin 5) : ∀ᵐ t ∂half, ⇑(A i p t) =ᵐ[half] fun x =>
        (b t x i : ℂ) * (p t).val i x := by
      filter_upwards [(M i).formula (slice V i p), slice_ae i p] with t h ht
      rw [ht] at h
      exact h
    rw [sum_apply]
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun i => A i p),
      ae_all_iff.mpr he] with t ht ht'
    rw [ht]
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun i => A i p t),
      ae_all_iff.mpr ht'] with x hx hx'
    rw [hx]
    exact Finset.sum_congr rfl (fun i _ => hx' i)

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.jet_mult

