import LengthGrowth.ActualFlow.CorrectorJoint
import LengthGrowth.ActualFlow.JoinStrong

/-! Both moving correction modes have continuous forcing supported away
from the core and the right edge. The speed cancels the constant drift. -/

noncomputable section
open Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
open Corrector

variable {R M ω : ℝ} {w : ℝ → ℝ}

private theorem force_off (hw : ContDiff ℝ 4 w) (t x : ℝ)
    (h : w =ᶠ[𝓝 (R+ω*t-x)] 0) :
    fastDrift w (fun _ => -ω) R ω t x = 0 ∧
    driftTerm w (fun _ => -ω) R ω t x = 0 := by
  rw [fast_transport w _ hw, driftTerm, transport w hw, Corrector.residual,
    h.iteratedDeriv_eq 4, h.iteratedDeriv_eq 2, h.eq_of_nhds]
  simp

theorem fast_force (h : UnitMass R M w) (hR : 1 ≤ R) :
    Continuous (Function.uncurry (fastDrift w (fun _ => -ω) R ω)) ∧
    ∀ t : ℝ, 0 ≤ t → ∀ x : ℝ, R+ω*t ≤ x → fastDrift w (fun _ => -ω) R ω t x = 0 := by
  refine ⟨fast_drift_cont R ω h.smooth continuous_const, fun t _ x hx => ?_⟩
  exact (force_off h.smooth t x (h.outside (R+ω*t-x) (.inl (by linarith)))).1

theorem slow_force (h : Normalized R M w) (hR : 1 ≤ R) :
    Continuous (Function.uncurry (driftTerm w (fun _ => -ω) R ω)) ∧
    ∀ t : ℝ, 0 ≤ t → ∀ x : ℝ, R+ω*t ≤ x → driftTerm w (fun _ => -ω) R ω t x = 0 := by
  refine ⟨drift_cont R ω h.smooth continuous_const, fun t _ x hx => ?_⟩
  exact (force_off h.smooth t x (h.outside (R+ω*t-x) (.inl (by linarith)))).2

theorem fast_zero (h : UnitMass R M w) (hR : 1 ≤ R) (hω : 0 ≤ ω)
    (t : ℝ) (ht : 0 ≤ t) (x : ℝ) (hx : x ≤ (R+ω*t)/4) :
    fastDrift w (fun _ => -ω) R ω t x = 0 :=
  (force_off h.smooth t x (h.outside (R+ω*t-x)
    (.inr (by linarith [mul_nonneg hω ht])))).1

theorem slow_zero (h : Normalized R M w) (hR : 1 ≤ R) (hω : 0 ≤ ω)
    (t : ℝ) (ht : 0 ≤ t) (x : ℝ) (hx : x ≤ (R+ω*t)/4) :
    driftTerm w (fun _ => -ω) R ω t x = 0 :=
  (force_off h.smooth t x (h.outside (R+ω*t-x)
    (.inr (by linarith [mul_nonneg hω ht])))).2

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.fast_force
#print axioms LengthGrowth.RotatingFront.Rows.Join.slow_force
#print axioms LengthGrowth.RotatingFront.Rows.Join.fast_zero
#print axioms LengthGrowth.RotatingFront.Rows.Join.slow_zero
