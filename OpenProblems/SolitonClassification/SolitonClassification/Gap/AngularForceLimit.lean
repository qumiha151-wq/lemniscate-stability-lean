import SolitonClassification.Gap.NormalizeFlux

/-! # The finite angular rate in the local frame -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
open Branch
namespace Selected
open SlowStress
namespace Gap

namespace Spot
variable {s : ℕ → Support} {t : ℕ → ℝ} {k : ℝ} (o : Spot s t)

def current (k : ℝ) := normalizedFlux drift o.Q k o.R o.X o.Y 1

theorem flux_one (a : Aligned s k) :
    Tendsto (fun n => (s n).flux drift (t n) 1) atTop (𝓝 (o.current k)) := by
  have h : Continuous (fun x : ℝ × ℝ × ℝ => source drift x.1 x.2.1 x.2.2) := by
    unfold source
    fun_prop
  have v := (h.tendsto _).comp (o.radius.prodMk_nhds (o.loadX.prodMk_nhds o.loadY))
  have e : (k:ℂ)≠0 := by exact_mod_cast a.nonzero
  simpa only [Support.flux,current,normalizedFlux,map_one,one_mul,Pi.div_apply,Function.comp_def]
    using! ((o.zoom.ofReal.pow 3).div (a.raw t).ofReal e).mul v

theorem mean (a : Aligned s k) :
    Tendsto (fun n => ((s n).κ (t n):ℂ)*(s n).mean (t n)) atTop (𝓝 (o.current k)) := by
  have h := (a.y_time t).ofReal.mul (o.flux_one a)
  rw [Complex.ofReal_one,one_mul] at h
  apply h.congr'
  filter_upwards [(a.raw t).eventually_ne a.nonzero] with n i
  exact ((s n).normalized _ i).symm

theorem localForce (a : Aligned s k) :
    Tendsto (fun n => (s n).localForce (t n)) atTop (𝓝 (o.current k)) := by
  have h := a.factor.mul ((o.mean a).add (a.tail t))
  rw [add_zero,one_mul] at h
  exact h.congr fun n => by rw [Support.localForce,←mul_add]

theorem force_norm (a : Aligned s k) :
    Tendsto (fun n => ‖(s n).force (t n)‖) atTop (𝓝 ‖o.current k‖) :=
  (o.localForce a).norm.congr fun n => by rw [(s n).force_eq,norm_mul,(s n).phase_unit,one_mul]

end Spot

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.Spot.force_norm
#print axioms ClosedSimilarity.Limits.Selected.Gap.Spot.localForce
