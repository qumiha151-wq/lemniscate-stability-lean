import LengthGrowth.ActualFlow.RowsPair
import LengthGrowth.ActualFlow.RowsPositive
noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows
open FourierTransform SchwartzMap LineDeriv
open scoped ContDiff
set_option maxHeartbeats 1000000


def stateMap : HD →L[ℂ] H :=
  (coordL 0).comp hilbertJet.symm.toContinuousLinearMap

def rateMap (A : D →L[ℂ] H) (η : ℝ) : HD →L[ℂ] H :=
  (A + (η:ℂ) • coordL 0).comp hilbertJet.symm.toContinuousLinearMap

theorem rate_apply (A : D →L[ℂ] H) (η : ℝ) (p : HD) :
    rateMap A η p = A (hilbertJet.symm p) + η • (hilbertJet.symm p).val 0 := by
  change A (hilbertJet.symm p) + (η:ℂ) • (hilbertJet.symm p).val 0 = _
  rw [Complex.coe_smul]
  rfl

theorem point_rate {A : D →L[ℂ] H} {η ξ : ℝ} {p : HD} {f : H}
    (he : pencil A (freq η ξ) (hilbertJet.symm p) = f) :
    ((2 * (Real.pi:ℂ) * ξ) * Complex.I) • stateMap p = f + rateMap A η p := by
  rw [← he]
  change _ = freq η ξ • stateMap p - A (hilbertJet.symm p) +
    (A (hilbertJet.symm p) + (η:ℂ) • stateMap p)
  rw [freq,add_smul,neg_smul]
  abel

theorem weak_fourier {A : D →L[ℂ] H} {η : ℝ} (u : Time HD) (f : Time H)
    (he : ∀ᵐ ξ ∂(volume : Measure ℝ),
      pencil A (freq η ξ) (hilbertJet.symm ((𝓕 u) ξ)) = (𝓕 f) ξ)
    (φ : 𝓢(ℝ, ℂ)) :
    (∫ t : ℝ, (∂_{(1:ℝ)} φ) t • stateMap (u t)) =
      -(∫ t : ℝ, φ t • (f t + rateMap A η (u t))) := by
  refine (pair_map stateMap (∂_{(1:ℝ)} φ) u).trans (Eq.trans ?_
    (congrArg Neg.neg (pair_sum (rateMap A η) φ u f)).symm)
  rw [← integral_neg]
  apply integral_congr_ae
  filter_upwards [he] with ξ hx
  rw [test_derivative,← point_rate hx,neg_mul,neg_smul,mul_comm,mul_smul]

theorem weak_solution {A : D →L[ℂ] H} {η : ℝ} (u : Time HD) (f : Time H)
    (he : ∀ᵐ ξ ∂(volume : Measure ℝ),
      pencil A (freq η ξ) (hilbertJet.symm ((𝓕 u) ξ)) = (𝓕 f) ξ) :
    Shifted A η f (hilbertJet.symm.toContinuousLinearMap.compLp u) := by
  intro φ hφ hc
  obtain ⟨ψ,hψ,hd⟩ := real_test φ hφ hc
  have e := hilbertJet.symm.toContinuousLinearMap.coeFn_compLp u
  refine Eq.trans ?_ ((weak_fourier u f he ψ).trans ?_)
  · apply integral_congr_ae
    filter_upwards [e] with t ht
    rw [hd,Complex.coe_smul,ht]
    rfl
  · congr 1
    apply integral_congr_ae
    filter_upwards [e] with t ht
    rw [hψ,Complex.coe_smul,rate_apply,← add_assoc,ht]
    rfl

/-- The solution operator acts between full-line L² spaces.
The frequency convention is the one in Mathlib, including the factor 2π. -/
theorem shifted_solver {A : D →L[ℂ] H} {η : ℝ} (h : GoodLine A η) :
    ∃ T : Time H →L[ℂ] Time D, ∀ g : Time H, Shifted A η g (T g) := by
  obtain ⟨T,ht⟩ := frequency_lift h
  let F := (Lp.fourierTransformₗᵢ ℝ H).toContinuousLinearEquiv.toContinuousLinearMap
  let G := (Lp.fourierTransformₗᵢ ℝ HD).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let J := hilbertJet.symm.toContinuousLinearMap.compLpL 2 (volume : Measure ℝ)
  refine ⟨J.comp (G.comp (T.comp F)),fun g => ?_⟩
  apply weak_solution (𝓕⁻ (T (𝓕 g))) g
  rw [fourier_fourierInv_eq]
  exact ht _

end LengthGrowth.RotatingFront.Rows

#print axioms LengthGrowth.RotatingFront.Rows.shifted_solver
