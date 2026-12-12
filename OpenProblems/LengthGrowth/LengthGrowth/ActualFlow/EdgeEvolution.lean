import LengthGrowth.ActualFlow.RowsPair
import LengthGrowth.ActualFlow.RowsHilbert
import LengthGrowth.ActualFlow.RowsFrequencies
import LengthGrowth.ActualFlow.RowsMultiplier

/-! Evolution on a closed jet subspace. The frequency family takes values in
the original product norm. The Hilbert product is used only for inverting the
Fourier transform, with no isometry assumption on the change of norm. -/

noncomputable section
open MeasureTheory Filter
open FourierTransform SchwartzMap LineDeriv
open scoped ContDiff

namespace LengthGrowth.RotatingFront.Rows.Edge

set_option maxHeartbeats 1000000

/-- Translate a multiplier identity for two observations of a Hilbert-space
valued unknown into a weak equation in the original space. -/
private theorem pair_equation {W : Type} [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] [CompleteSpace W] (J B : W →L[ℂ] H)
    (u : Time W) (f : Time H)
    (he : ∀ᵐ (ξ : ℝ) ∂(volume : Measure ℝ),
      ((2 * (Real.pi : ℂ) * ξ) * Complex.I) • J ((𝓕 u) ξ) =
        (𝓕 f) ξ + B ((𝓕 u) ξ))
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    (∫ t : ℝ, deriv φ t • J (u t)) = -(∫ t : ℝ, φ t • (f t + B (u t))) := by
  obtain ⟨ψ, hψ, hd⟩ := real_test φ hφ hc
  have hp : (∫ t : ℝ, (∂_{(1 : ℝ)} ψ) t • J (u t)) =
      -(∫ t : ℝ, ψ t • (f t + B (u t))) := by
    refine (pair_map J (∂_{(1 : ℝ)} ψ) u).trans (Eq.trans ?_
      (congrArg Neg.neg (pair_sum B ψ u f)).symm)
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards [he] with ξ hx
    rw [test_derivative, ← hx, neg_mul, neg_smul, mul_comm, mul_smul]
  simp only [hd, hψ, Complex.coe_smul] at hp
  exact hp

private theorem hilbert_solver {W : Type} [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] [CompleteSpace W] (J B : W →L[ℂ] H)
    (S : ℝ → H →L[ℂ] W) (hs : Continuous S) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ ξ, ‖S ξ‖ ≤ C) (he : ∀ (ξ : ℝ) (f : H),
      ((2 * (Real.pi : ℂ) * ξ) * Complex.I) • J (S ξ f) = f + B (S ξ f)) :
    ∃ U : Time H →L[ℂ] Time W, ∀ g : Time H, ∀ φ : ℝ → ℝ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ t, deriv φ t • J (U g t)) = -(∫ t, φ t • (g t + B (U g t))) := by
  obtain ⟨M, _, hm⟩ := multiplier hs hC hb
  let F := (Lp.fourierTransformₗᵢ ℝ H).toContinuousLinearEquiv.toContinuousLinearMap
  let G := (Lp.fourierTransformₗᵢ ℝ W).symm.toContinuousLinearEquiv.toContinuousLinearMap
  refine ⟨G.comp (M.comp F), fun g => ?_⟩
  apply pair_equation J B (𝓕⁻ (M (𝓕 g))) g
  rw [fourier_fourierInv_eq]
  filter_upwards [hm (𝓕 g)] with ξ hx
  rw [hx]
  exact he ξ ((𝓕 g) ξ)

/-- A continuous family of right inverses with any uniform norm bound
suffices. There is no initial trace assumption. -/
theorem evolution_of_bound (E : Submodule ℂ Jet) (hc : IsClosed (E : Set Jet))
    (A : E →L[ℂ] H) (η : ℝ) (S : ℝ → H →L[ℂ] E) (hs : Continuous S)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ ξ, ‖S ξ‖ ≤ C)
    (he : ∀ (ξ : ℝ) (f : H), freq η ξ • (S ξ f).val 0 - A (S ξ f) = f) :
    ∃ T : Time H →L[ℂ] Time E, ∀ g : Time H, ∀ φ : ℝ → ℝ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ t, deriv φ t • (T g t).val 0) =
        -(∫ t, φ t • (g t + A (T g t) + η • (T g t).val 0)) := by
  let V : Submodule ℂ (PiLp 2 (fun _ : Fin 5 => H)) :=
    E.map packJet.toLinearEquiv.toLinearMap
  have hV : IsClosed (V : Set (PiLp 2 (fun _ : Fin 5 => H))) :=
    packJet.toHomeomorph.isClosedMap _ hc
  have : CompleteSpace V := hV.completeSpace_coe
  let e : E ≃L[ℂ] V := packJet.submoduleMap E
  let P := e.toContinuousLinearMap
  let Q := e.symm.toContinuousLinearMap
  let J : V →L[ℂ] H := ((ContinuousLinearMap.proj (0 : Fin 5)).comp E.subtypeL).comp Q
  let B : V →L[ℂ] H := A.comp Q + (η : ℂ) • J
  have hcont : Continuous (fun ξ => P.comp (S ξ)) :=
    continuous_const.clm_comp hs
  have hnorm (ξ : ℝ) : ‖P.comp (S ξ)‖ ≤ ‖P‖ * C :=
    (P.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left (hb ξ) (norm_nonneg P))
  have hpoint (ξ : ℝ) (f : H) :
      ((2 * (Real.pi : ℂ) * ξ) * Complex.I) • J (P (S ξ f)) =
        f + B (P (S ξ f)) := by
    have hqp : Q (P (S ξ f)) = S ξ f := e.symm_apply_apply _
    change _ • (Q (P (S ξ f))).val 0 =
      f + (A (Q (P (S ξ f))) + (η : ℂ) • (Q (P (S ξ f))).val 0)
    rw [hqp]
    conv_rhs => lhs; rw [← he ξ f]
    rw [freq, add_smul, neg_smul]
    abel
  obtain ⟨U, hU⟩ := hilbert_solver J B (fun ξ => P.comp (S ξ)) hcont
    (mul_nonneg (norm_nonneg P) hC) hnorm hpoint
  refine ⟨(Q.compLpL 2 volume).comp U, fun g φ hφ hsupport => ?_⟩
  have hq := Q.coeFn_compLp (U g)
  change (∫ t, deriv φ t • (Q.compLp (U g) t).val 0) =
    -(∫ t, φ t • (g t + A (Q.compLp (U g) t) + η • (Q.compLp (U g) t).val 0))
  refine Eq.trans ?_ ((hU g φ hφ hsupport).trans ?_)
  · apply integral_congr_ae
    filter_upwards [hq] with t ht
    rw [ht]
    rfl
  · congr 1
    apply integral_congr_ae
    filter_upwards [hq] with t ht
    change φ t • (g t + (A (Q (U g t)) + (η : ℂ) • (Q (U g t)).val 0)) = _
    rw [Complex.coe_smul, ← add_assoc, ht]
    rfl

/-- Specialization to the uniform bound for the edge resolvent. -/
theorem evolution (E : Submodule ℂ Jet) (hc : IsClosed (E : Set Jet))
    (A : E →L[ℂ] H) (η : ℝ) (S : ℝ → H →L[ℂ] E)
    (hs : Continuous S) (hb : ∀ ξ, ‖S ξ‖ ≤ 60)
    (he : ∀ (ξ : ℝ) (f : H), freq η ξ • (S ξ f).val 0 - A (S ξ f) = f) :
    ∃ T : Time H →L[ℂ] Time E, ∀ g : Time H, ∀ φ : ℝ → ℝ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ t, deriv φ t • (T g t).val 0) =
        -(∫ t, φ t • (g t + A (T g t) + η • (T g t).val 0)) :=
  evolution_of_bound E hc A η S hs (by norm_num) hb he

end LengthGrowth.RotatingFront.Rows.Edge

#print axioms LengthGrowth.RotatingFront.Rows.Edge.evolution

