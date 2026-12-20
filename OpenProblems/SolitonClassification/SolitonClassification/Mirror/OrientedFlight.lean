import SolitonClassification.Mirror.SignedOrbit

/-! # Realizing the signed reference flight in the existing five-component flow -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Mirror
open Reflection SlowStress

def model (σ a H x : ℝ) := signedOrbit σ a (H*x)
def data (σ : ℝ) (v : ℝ × ℝ) : ℝ × ℝ := (σ*v.1,v.2)

theorem data_cd (σ : ℝ) : ContDiff ℝ ∞ (data σ) :=
  (contDiff_const.mul contDiff_fst).prodMk contDiff_snd

theorem model_start {a : ℝ} (i : 0<a) (σ : ℝ) :
    signedOrbit σ a 0=initial (σ*a) := by
  rw [signedOrbit,orbit_zero i,orient,initial,initial]
  ext <;> dsimp <;> ring

theorem model_end (σ a H : ℝ) : model σ a H 1=signedOrbit σ a H := by
  rw [model,mul_one]

variable {σ a : ℝ} (h : Sign σ) (i : 0<a)
include h i

theorem model_solves (H : ℝ) :
    Flight (σ*a,H) ⊤ (model σ a H) := by
  rw [Flight,scales_zero]
  constructor
  · rw [model,mul_zero,model_start i]
  · intro s _
    exact region_zero _ (width_pos i _)
  intro s _
  have g := (signed_d h i (H*s)).scomp s ((hasDerivAt_id' s).const_mul H)
  rw [mul_one,velocity_scale] at g
  unfold model signedOrbit orient orbit
  rw [at_top _ _ _ _ _ _ _ (width_pos i _)]
  exact g.hasDerivWithinAt

theorem model_unique {H : ℝ} {z : ℝ → State} (p : Flight (σ*a,H) ⊤ z) :
    EqOn z (model σ a H) (Icc 0 1) :=
  Sampler.Solves.unique p (model_solves h i H) region_open field_cd

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.model_solves
#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.model_unique
