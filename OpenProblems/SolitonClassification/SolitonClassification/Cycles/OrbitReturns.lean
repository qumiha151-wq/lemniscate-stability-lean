import SolitonClassification.Cycles.ReducedReturn

/-! # Exact endpoint identities for initial phase, aspect ratio, scale and elapsed time -/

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

theorem Evaluates.limit {F : MapFamily} {b : Base} (v : Evaluates F b) :
    ∀ᶠ x in 𝓝 b, ∀ z, sampler.Solves force3 arena ⊤ x.1 x.2 z → z 1=F x ⊤ := by
  obtain ⟨_,r⟩ := v
  exact r.mono fun _ h => h ⊤ le_top

def phaseData (σ t : ℝ) (k : ℕ) (r : ℝ) : Base :=
  (center (elapsedAt (2*k) t),ellipsePoint σ t 1 r)
def scaleData (σ t : ℝ) (k : ℕ) (R : ℝ) : Base :=
  (center (R*elapsedAt (2*k) t),start σ t R)

theorem shift_rule {F : MapFamily} {σ t : ℝ} {k : ℕ} (h : Sign σ) (i : 0<t)
    (v : ReturnsAt F (launch σ t k)) :
    ∀ᶠ r in 𝓝 (0:ℝ), endMap F ⊤ (phaseData σ t k r)=ellipsePoint σ t 1 r := by
  have g : Tendsto (phaseData σ t k) (𝓝 0) (𝓝 (launch σ t k)) := by
    simpa only [point_zero _ _ i] using!
      (tendsto_const_nhds (x:=center (elapsedAt (2*k) t))).prodMk_nhds
        (point_d h i 1 0).continuousAt.tendsto
  filter_upwards [g.eventually v.2.limit] with r l
  have a := mean_path h i one_pos r (elapsedAt (2*k) t)
  rw [one_mul] at a
  exact (l _ a).symm.trans ((model_end _ _ _ _ _).trans (point_return _ _ i k r))

theorem fixed {F : MapFamily} {σ t : ℝ} {k : ℕ} (h : Sign σ) (i : 0<t)
    (v : ReturnsAt F (launch σ t k)) :
    F (launch σ t k) ⊤=start σ t 1 := by
  have a := (shift_rule h i v).self_of_nhds
  rw [phaseData,point_zero _ _ i] at a
  exact a

end Cycles

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.shift_rule
#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.fixed
