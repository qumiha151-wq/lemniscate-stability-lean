import SolitonClassification.Cycles.VariedReturns

/-! # Differentiate an exact return identity along any scalar variation -/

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

def axisX (s : ℝ) : Body := ((s,0),0)
def axisY (s : ℝ) : Body := ((0,s),0)
def axisW (s : ℝ) : Body := ((0,0),s)
def axisH (s : ℝ) : Control := ((s,0),0,0)

def differential (F : MapFamily) (b : Base) : Base →L[ℝ] Body :=
  (ContinuousMap.evalCLM ℝ (⊤:Index)).comp (fderiv ℝ F b)

theorem variation {F : MapFamily} {b : Base} (v : ReturnsAt F b) {r : ℝ}
    {z : ℝ → Base} {u : ℝ → Body} {l : Base} {a : Body}
    (p : z r=b) (d : HasDerivAt z l r) (e : HasDerivAt u a r)
    (j : ∀ᶠ s in 𝓝 r, endMap F ⊤ (z s)=u s) : differential F b l=a := by
  have q : HasFDerivAt (endMap F ⊤) (differential F b) (z r) := by
    rw [p]
    exact (ContinuousMap.evalCLM ℝ (⊤:Index)).hasFDerivAt.comp b
      (v.1.differentiableAt (by simp)).hasFDerivAt
  exact (q.comp_hasDerivAt r d).unique (e.congr_of_eventuallyEq j)

def spike (t : ℝ) := γ-(-D*t)^2/3

theorem spike_ne {t : ℝ} (i : 0<t) (j : t≠1) : spike t≠0 := by
  have u := axis_factor i j 0
  rw [axisValue,if_pos (by decide)] at u
  intro e
  rw [spike] at e
  exact u (by linarith)

theorem moving_axis {σ t : ℝ} (h : Sign σ) (i : 0<t) {s : ℝ}
    (e : ellipsePoint σ t 1 s=start σ t 1) :
    HasDerivAt (ellipsePoint σ t 1) (axisX (spike t)) s := by
  have j : width t s=1 := by simpa only [ellipsePoint,start,one_mul] using congrArg Prod.snd e
  have u := point_d h i 1 s
  rw [e,j] at u
  apply u.congr_deriv
  simp [vector,start,axisX,spike,mul_pow,h.sq]
  ring

end Cycles

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.variation
#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.moving_axis
