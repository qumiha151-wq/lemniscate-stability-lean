import SolitonClassification.Cycles.ShortVariation

/-! # Solve for scaled displacement on a short time interval -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Cycles
open Reflection SlowStress Mirror
namespace Discrete

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {P V : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace E]
    {F : P × E → V} {U : Set (P × E)} {b : Sampler V E}
    {p : P} {x : E}

abbrev Start (P E : Type) := (ℝ × P) × E

def inflate (w : Start P E × E) : P × E :=
  (w.1.1.2,w.1.2+w.1.1.1 • w.2)

def frozen (b : Sampler V E) (f : V) (s : ℝ) :=
  ∫ t in (0:ℝ)..s, b.pick ⊤ t f

omit [CompleteSpace E] in
theorem inflate_smooth : ContDiff ℝ ∞ (inflate (P:=P) (E:=E)) := by
  unfold inflate
  fun_prop

theorem frozen_d (b : Sampler V E) (f : V) (s : ℝ) :
    HasDerivAt (frozen b f) (b.pick ⊤ s f) s := by
  have a := b.regular ⊤ _ (continuous_const (y:=f))
  exact intervalIntegral.integral_hasDerivAt_right (a.intervalIntegrable _ _)
    (a.stronglyMeasurableAtFilter _ _) a.continuousAt

def ScaledPath (b : Sampler V E) (F : P × E → V) (U : Set (P × E))
    (u : Start P E) (z : ℝ → E) :=
  b.Solves (F ∘ inflate) (inflate ⁻¹' U) ⊤ u 0 z

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem frozen_solves (b : Sampler V E) (F : P × E → V) (t : (p,x)∈U) :
    ScaledPath b F U ((0,p),x) (frozen b (F (p,x))) := by
  refine ⟨by simp [frozen],fun _ _ => ?_,fun s _ => ?_⟩
  · simpa only [mem_preimage,inflate,zero_smul,add_zero] using t
  simpa only [Function.comp_apply,inflate,zero_smul,add_zero] using
    (frozen_d b (F (p,x)) s).hasDerivWithinAt

end Discrete

end Cycles

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.Discrete.frozen_solves
