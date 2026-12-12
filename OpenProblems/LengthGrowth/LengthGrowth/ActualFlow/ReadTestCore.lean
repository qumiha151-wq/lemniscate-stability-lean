import LengthGrowth.ActualFlow.ReadCoreMain
import LengthGrowth.ActualFlow.ReadEnvelope

/-! Quantitative form of the final slice estimates. A single constant
uniform in the initial length suffices. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Quarter Matching
open Edge Corrector

variable {a : Profile} {R η C K ρ M N : ℝ} {k w v : ℝ → ℝ}
variable {D J F T : ℝ}

namespace ReadFamily

variable (S : ReadFamily a R D η K M N J ρ F T)

def restBounds (A : ℝ) : Prop :=
  (∀ᵐ t ∂half, endNorm (lengthAt R a.w t) (S.rest 0 t) ≤
    A/R^2 * (1+Real.sqrt (lengthAt R a.w t)) * Real.exp (-(2*η)*t)) ∧
  (∀ g j : Forcing, ‖g‖ ≤ 1/R → ‖j‖ ≤ 1/R →
    ∀ᵐ t ∂half, endNorm (lengthAt R a.w t) (S.rest g t - S.rest j t) ≤
      (A/R*‖g-j‖) * (1+Real.sqrt (lengthAt R a.w t)) * Real.exp (-(2*η)*t))

theorem slice_test (ha : Matching.Front a) (hw : 0 < a.w) (hD : 0 < D)
    (hη : 0 < η) (K M N J ρ F T : ℝ) {A : ℝ} (hA : 0 < A) :
    ∀ᶠ R : ℝ in atTop, ∀ S : ReadFamily a R D η K M N J ρ F T,
      S.restBounds A → ∃! g : Forcing, S.solves (1/R) g := by
  obtain ⟨H,hH,hh⟩ := read_envelope hw hη
  filter_upwards [rest_limit ha hw hD hη K M N J ρ F T,
    eventually_ge_atTop ((4*H*A)^2)] with R h hR S hS
  have hr := S.domain.long
  have hp := zero_lt_one.trans_le hr
  have hs : 4*H*A ≤ Real.sqrt R := Real.le_sqrt_of_sq_le hR
  have hb : H * Real.sqrt R * (A/R) ≤ 1/4 := by
    rw [← mul_div_assoc,div_le_iff₀ hp]
    have hu := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg R)
    rw [Real.mul_self_sqrt hp.le] at hu
    linarith only [hu]
  refine h S ((hh R hr (A/R^2) (by positivity) _ hS.1).mono (by positivity) ?_) ?_
  · exact (le_of_eq (show H*Real.sqrt R*(A/R^2) = H*Real.sqrt R*(A/R)*(1/R) by ring)).trans
      ((mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ 1/R)).trans_eq (by ring))
  intro g j hg hj
  refine (hh R hr (A/R*‖g-j‖) (by positivity) (S.rest g - S.rest j)
    (hS.2 g j hg hj)).mono (by positivity) ?_
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hb (norm_nonneg _)).trans_eq (by ring)

end ReadFamily

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.ReadFamily.slice_test
