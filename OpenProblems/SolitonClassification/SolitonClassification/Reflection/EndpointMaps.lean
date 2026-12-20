import SolitonClassification.Reflection.FamilyOfFlights

/-! # Linear endpoint observations and transversality at every noncircular axis ratio -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Reflection
open SlowStress

def last (c : State →L[ℝ] ℝ) : Path State →L[ℝ] Data ℝ :=
  (c.compLeftContinuous ℝ Index).comp (sectionAt 1)

def getX : State →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ _ _)
def getY : State →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ _ _)
def getJ : State →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ _ ℝ).comp (ContinuousLinearMap.snd ℝ _ _)
def getW : State →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
def getPsi : State →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))

theorem last_eq (c : State →L[ℝ] ℝ) (u : Path State) (n : Index) :
    last c u n=c (slice u n 1) := by rw [slice,clip_one];rfl

def sectionX (S : Flights) (v : ℝ × ℝ) := last getX (S v)

variable {S : Flights} {N : ℕ} {v : ℝ × ℝ}

theorem Running.result (h : Running N S v) : sectionX S v ⊤=abscissa v.1 v.2 := by
  rw [sectionX,last_eq,(h.2.2 ⊤ le_top).endpoint h.1];rfl

theorem Running.x_cd (h : Running N S v) : ContDiffAt ℝ ∞ (sectionX S) v :=
  (last getX).contDiff.contDiffAt.comp v h.2.1

theorem simple_return {t : ℝ} (i : t∈Ioo (0:ℝ) 1)
    (a : ∀ᶠ v in 𝓝 (t,quarterMass t), Running N S v) :
    Shooting.slope (sectionX S) t (quarterMass t) ⊤≠0 := by
  refine Shooting.simple a.self_of_nhds.x_cd ?_ (transverse i.1) ?_
  · have f : Continuous (fun H : ℝ => (t,H)) := continuous_const.prodMk continuous_id'
    exact ((f.tendsto _).eventually a).mono fun _ j => j.result
  have k := transverse_neg i.1 i.2
  rw [(transverse i.1).deriv] at k
  exact k.ne

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.simple_return
