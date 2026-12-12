import LengthGrowth.ActualFlow.CorrectorShape
import LengthGrowth.ActualFlow.CorrectorResponse
import LengthGrowth.ActualFlow.CorrectorKinematics
import LengthGrowth.ActualFlow.CorrectorNorm
import LengthGrowth.ActualFlow.CorrectorLinear
noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Corrector
set_option maxHeartbeats 800000

def Cost (F : ℝ → ℝ → ℝ) (R ω η b : ℝ) : Prop :=
  IntegrableOn (fun t => ∫ x in (0:ℝ)..(R+ω*t), (Real.exp (η*t)*F t x)^2) (Ioi 0) ∧
    energy F R ω η ≤ b

/-- The scalar response is exactly one even for an unknown centre C.
The support is contained in the constant-curvature region. -/
structure Control (w : ℝ → ℝ) (R M ω η : ℝ) : Prop where
  endpoints : ∀ t : ℝ, 0 ≤ t → ∀ x : ℝ, x ≤ (R+ω*t)/4 ∨ R+ω*t ≤ x →
    ∀ n : ℕ, iteratedDeriv n (transported w R ω t) x = 0
  unit : ∀ (c : ℝ → ℝ) (C : ℝ), (∀ x ∈ Icc (R/2) (3*R/4), c x = C - Real.cos (R-x)) →
    (∫ x in (0:ℝ)..R, c x * transported w R ω 0 x) = 1
  spatial : ∀ n : ℕ, n ≤ 4 → Cost (spaceTerm w R ω n) R ω η (8*M^2/R)
  temporal : Cost (timeTerm w R ω) R ω η (32*M^2/R)
  defect : ∀ g : ℝ → ℝ, Continuous g → (∀ t : ℝ, 0 ≤ t → |ω+g t| ≤ R⁻¹) →
    Cost (driftTerm w g R ω) R ω η (32*M^2/R^3)

theorem Normalized.control {R M ω η : ℝ} {w : ℝ → ℝ} (h : Normalized R M w)
    (hR : 1 ≤ R) (hω : 0 ≤ ω) (hu : ω ≤ 1) (hη : η ≤ 1/8) :
    Control w R M ω η := by
  have hp : 0 < R := zero_lt_one.trans_le hR
  refine ⟨quiet hR h.outside hω,fun c C =>
    initial_response hR (fun y hy => (h.outside y hy).eq_of_nhds) h.response c C ω,?_,?_,?_⟩
  · intro n hn
    have hb := energy_bound (space_cont R ω h.smooth n hn) hR hω hu hη
      (fun t _ => space_bound R ω h.size n hn t)
    exact ⟨hb.1,hb.2.trans_eq (by field_simp)⟩
  · have hb := energy_bound (time_cont R ω h.smooth) hR hω hu hη
      (fun t _ => time_bound R h.smooth hω hu h.size t)
    exact ⟨hb.1,hb.2.trans_eq (by field_simp; ring)⟩
  · intro g hg he
    have hb := energy_bound (drift_cont R ω h.smooth hg) hR hω hu hη
      (fun t ht => drift_bound h (he t ht) t)
    exact ⟨hb.1,hb.2.trans_eq (by field_simp; ring)⟩

theorem uniform_corrector :
    ∃ (ζ : ℝ → ℝ) (M : ℝ), 0 ≤ M ∧ ∀ R : ℝ, 1 ≤ R →
      Normalized R M (mode (window ζ R⁻¹)) ∧
      ∀ ω η : ℝ, 0 ≤ ω → ω ≤ 1 → η ≤ 1/8 →
        Control (mode (window ζ R⁻¹)) R M ω η := by
  obtain ⟨ζ,M,hm,hn⟩ := exists_normalized
  exact ⟨ζ,M,hm,fun R hR => ⟨hn R hR,fun _ _ hω hu hη => (hn R hR).control hR hω hu hη⟩⟩

end LengthGrowth.RotatingFront.Corrector

#print axioms LengthGrowth.RotatingFront.Corrector.uniform_corrector
#print axioms LengthGrowth.RotatingFront.Corrector.right_inverse
