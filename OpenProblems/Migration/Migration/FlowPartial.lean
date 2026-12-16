import Migration.FlowLabel
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff RealInnerProductSpace
open MigrationGeometry.Wave
namespace MigrationGeometry.Chart
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {Y V G : ℝ → ℝ → E}

def linear (v w : E) : (ℝ × ℝ) →L[ℝ] E :=
  ((1 : ℝ →L[ℝ] ℝ).smulRight v).coprod ((1 : ℝ →L[ℝ] ℝ).smulRight w)

theorem linear_apply (v w : E) (x : ℝ × ℝ) : linear v w x = x.1 • v + x.2 • w := rfl

theorem joint (dt : ∀ t q, HasDerivAt (fun r => Y r q) (V t q) t)
    (dx : ∀ t q, HasDerivAt (Y t) (G t q) q)
    (v : Continuous (Function.uncurry V)) (g : Continuous (Function.uncurry G)) (x : ℝ × ℝ) :
    HasStrictFDerivAt (Function.uncurry Y) (linear (V x.1 x.2) (G x.1 x.2)) x := by
  refine hasStrictFDerivAt_uncurry_coprod (𝕜 := ℝ) (f := Y)
    (f₁ := fun t q => (1 : ℝ →L[ℝ] ℝ).smulRight (V t q))
    (f₂ := fun t q => (1 : ℝ →L[ℝ] ℝ).smulRight (G t q))
    (Eventually.of_forall fun z => (dt z.1 z.2).hasFDerivAt)
    (Eventually.of_forall fun z => (dx z.1 z.2).hasFDerivAt) ?_ ?_
  · exact ((ContinuousLinearMap.smulRightL ℝ ℝ E 1).continuous.comp v).continuousAt
  · exact ((ContinuousLinearMap.smulRightL ℝ ℝ E 1).continuous.comp g).continuousAt

end

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {Y : ℝ → ℝ → E}

def motion (Y : ℝ → ℝ → E) (t q : ℝ) := deriv (fun u => Y u q) t

theorem total_of_diff {t x : ℝ} (h : DifferentiableAt ℝ (Function.uncurry Y) (t,x)) :
    Total Y t x (motion Y t x) (deriv (Y t) x) := by
  let L := fderiv ℝ (Function.uncurry Y) (t,x)
  have j : HasFDerivAt (Function.uncurry Y) L (t,x) := h.hasFDerivAt
  have v : HasDerivAt (fun u => Y u x) (L (1,0)) t := by
    have b := j.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))
    exact b
  have g : HasDerivAt (Y t) (L (0,1)) x := by
    have b := j.comp_hasDerivAt x ((hasDerivAt_const x t).prodMk (hasDerivAt_id' x))
    exact b
  refine ⟨L,h.hasFDerivAt,?_⟩
  intro a b
  rw [motion,v.deriv,g.deriv,← map_smul,← map_smul,← map_add]
  simp

end MigrationGeometry.Chart
#print axioms MigrationGeometry.Chart.joint
#print axioms MigrationGeometry.Chart.total_of_diff
