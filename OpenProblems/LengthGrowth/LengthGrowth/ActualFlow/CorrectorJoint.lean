import LengthGrowth.ActualFlow.CorrectorPair
import LengthGrowth.ActualFlow.CorrectorVector
import LengthGrowth.ActualFlow.CorrectorColumns
noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Corrector
set_option maxHeartbeats 800000

structure FastControl (w : ℝ → ℝ) (R M ω η : ℝ) : Prop where
  endpoints : ∀ t : ℝ, 0 ≤ t → ∀ x : ℝ, x ≤ (R+ω*t)/4 ∨ R+ω*t ≤ x →
    ∀ n : ℕ, iteratedDeriv n (fast w R ω t) x = 0
  spatial : ∀ n : ℕ, n ≤ 4 → Cost (fastSpace w R ω n) R ω η (8*M^2/R)
  temporal : Cost (fastTime w R ω) R ω η (72*M^2/R)
  defect : ∀ g : ℝ → ℝ, Continuous g → (∀ t : ℝ, 0 ≤ t → |ω+g t| ≤ R⁻¹) →
    Cost (fastDrift w g R ω) R ω η (200*M^2/R^3)

theorem UnitMass.control {R M ω η : ℝ} {w : ℝ → ℝ} (h : UnitMass R M w)
    (hR : 1 ≤ R) (hω : 0 ≤ ω) (hu : ω ≤ 1) (hη : η ≤ 1/8) :
    FastControl w R M ω η := by
  refine ⟨?_,fast_space_cost h.smooth hR hω hu hη h.size,
    fast_time_cost h.smooth hR hω hu hη h.size,
    fun g hg => fast_drift_cost h.smooth hR hω hu hη h.size h.slow hg⟩
  intro t ht x hx n
  have hh : R+ω*t-x < R/4 ∨ R/2 < R+ω*t-x := by
    rcases hx with h|h
    · exact .inr (by linarith [mul_nonneg hω ht])
    · exact .inl (by linarith)
  rw [fast_jet,(h.outside _ hh).iteratedDeriv_eq n]
  simp

/-- Two independent initial variations with uniform estimates on all
expanding intervals. The drift may be time-dependent. -/
theorem two_controls :
    ∃ (M N : ℝ), 0 ≤ M ∧ 0 ≤ N ∧ ∀ R : ℝ, 1 ≤ R →
      ∃ w v : ℝ → ℝ, UnitMass R M w ∧ Normalized R N v ∧
      ∀ ω η : ℝ, 0 ≤ ω → ω ≤ 1 → η ≤ 1/8 →
        FastControl w R M ω η ∧ Control v R N ω η ∧
        ∀ (c : ℝ → ℝ) (C : ℝ), (∀ x ∈ Icc (R/2) (3*R/4), c x = C - Real.cos (R-x)) →
          observables R c (fast w R ω 0) = (1,C) ∧
          observables R c (transported v R ω 0) = (0,1) := by
  obtain ⟨ζ,M,hm,ha⟩ := uniform_mass
  obtain ⟨ψ,N,hn,hb⟩ := exists_normalized
  refine ⟨M,N,hm,hn,fun R hR => ⟨_,_,ha R hR,hb R hR,?_⟩⟩
  intro ω η hω hu hη
  exact ⟨(ha R hR).control hR hω hu hη,(hb R hR).control hR hω hu hη,
    fun _ _ hc => exact_columns (ha R hR) (hb R hR) hc ω⟩

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Transfer the estimates of two columns to the joint right inverse.
When r is the square root of the length, the forcing loses no power of the length. -/
theorem joint_inverse (L : X →L[ℝ] Y) (R : Y →L[ℝ] X) (β : X →L[ℝ] ℝ × ℝ)
    (v₀ v₁ : X) (C M r : ℝ)
    (hLR : L.comp R = ContinuousLinearMap.id ℝ Y)
    (h₀ : β v₀ = (1,C)) (h₁ : β v₁ = (0,1))
    (hM : 0 ≤ M) (hr : 0 < r) (hR : ‖R‖ ≤ M) (hβ : ‖β‖ ≤ M*r)
    (hv : r * (‖v₀‖ + (1+|C|)*‖v₁‖) ≤ M)
    (he : r * (‖L v₀‖ + (1+|C|)*‖L v₁‖) ≤ 1)
    (hs : M^2 * r * (‖L v₀‖ + (1+|C|)*‖L v₁‖) ≤ 1/2) :
    ∃ S : (Y × ℝ × ℝ) →L[ℝ] X, ∀ f h, L (S (f,h)) = f ∧ β (S (f,h)) = h ∧
      ‖S (f,h)‖ ≤ (M+4*M^3)*‖f‖ + 4*M*‖h‖/r :=
  right_inverse_vector L R β (columns C v₀ v₁) M r hLR (invert_response β h₀ h₁)
    hM hr hR hβ
    ((mul_le_mul_of_nonneg_left (columns_norm C v₀ v₁) hr.le).trans hv)
    ((mul_le_mul_of_nonneg_left (columns_residual L C v₀ v₁) hr.le).trans he)
    ((mul_le_mul_of_nonneg_left (columns_residual L C v₀ v₁) (by positivity)).trans hs)

end LengthGrowth.RotatingFront.Corrector

#print axioms LengthGrowth.RotatingFront.Corrector.two_controls
#print axioms LengthGrowth.RotatingFront.Corrector.joint_inverse
