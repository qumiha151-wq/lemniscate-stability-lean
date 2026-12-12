import LengthGrowth.ActualFlow.RowsReality
import LengthGrowth.ActualFlow.RowsWeightTime
import LengthGrowth.ActualFlow.RowsFrequencyLift
noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows

open scoped ContDiff
set_option maxHeartbeats 800000

def Shifted (A : D →L[ℂ] H) (η : ℝ) (g : ℝ → H) (u : ℝ → D) : Prop :=
  ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    (∫ t, deriv φ t • (u t).val 0) = -(∫ t, φ t • (g t + A (u t) + η • (u t).val 0))

def PreservesReal (A : D →L[ℂ] H) : Prop := ∀ d, realH (A d) = A (realD d)

/-- Real data give a real solution by real projection in physical time.
No choice of a conjugate-symmetric representative in frequency is needed. -/
theorem real_shifted {A : D →L[ℂ] H} (ha : PreservesReal A) {η : ℝ}
    {g : ℝ → H} {u : ℝ → D} (hg : MemLp g 2 volume) (hu : MemLp u 2 volume)
    (hr : ∀ᵐ t ∂volume, realH (g t) = g t) (he : Shifted A η g u) :
    Shifted A η g (fun t => realD (u t)) := by
  intro φ hφ hc
  have h₀ : MemLp (fun t => (u t).val 0) 2 volume := (coordL 0).comp_memLp' hu
  have h₁ := integrable_test h₀ (hφ.continuous_deriv (by simp)) hc.deriv
  have h₂ : Integrable (fun t => φ t • (g t + A (u t) + η • (u t).val 0)) volume :=
    integrable_test ((hg.add (A.comp_memLp' hu)).add (h₀.const_smul η)) hφ.continuous hc
  have e := congrArg realH (he φ hφ hc)
  rw [map_neg,← realH.integral_comp_comm h₁,← realH.integral_comp_comm h₂] at e
  refine Eq.trans ?_ (e.trans ?_)
  · apply integral_congr_ae
    filter_upwards with t
    rw [realD_val,map_smul]
  · congr 1
    apply integral_congr_ae
    filter_upwards [hr] with t ht
    rw [map_smul,map_add,map_add,map_smul,ht,realD_val,ha]

theorem projected_solver {A : D →L[ℂ] H} (ha : PreservesReal A) {η : ℝ}
    (T : Time H →L[ℂ] Time D) (ht : ∀ g : Time H, Shifted A η g (T g)) :
    ∃ P : Time H →L[ℝ] Time D, ∀ g : Time H, (∀ᵐ t ∂volume, realH (g t) = g t) →
      Shifted A η g (P g) ∧ (∀ᵐ t ∂volume, realD (P g t) = P g t) := by
  let P := (realD.compLpL 2 volume).comp (T.restrictScalars ℝ)
  refine ⟨P,fun g hr => ?_⟩
  have ep : ⇑(P g) =ᵐ[volume] fun t => realD (T g t) := realD.coeFn_compLp (T g)
  have hw := real_shifted ha (Lp.memLp g) (Lp.memLp (T g)) hr (ht g)
  constructor
  · intro φ hφ hc
    refine Eq.trans ?_ ((hw φ hφ hc).trans ?_)
    · apply integral_congr_ae
      filter_upwards [ep] with t ht
      rw [ht]
    · congr 1
      apply integral_congr_ae
      filter_upwards [ep] with t ht
      rw [ht]
  · filter_upwards [ep] with t ht
    rw [ht,realD_realD]

end LengthGrowth.RotatingFront.Rows

#print axioms LengthGrowth.RotatingFront.Rows.projected_solver
