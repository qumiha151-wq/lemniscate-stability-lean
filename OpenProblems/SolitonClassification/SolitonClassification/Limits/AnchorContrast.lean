import SolitonClassification.Limits.AnchorDerivative

/-! # A nonzero denominator in the circular limit from successive sections -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

namespace Response
open Phased

theorem anchor_gap {q : ℝ} (s : q^2=3*γ) {ε c : ℕ → ℝ} {f g : ℕ → State} {z : State}
    (e : Tendsto ε atTop (𝓝 0)) (i : Tendsto f atTop (𝓝 (circle q)))
    (j : Tendsto g atTop (𝓝 (circle q)))
    (b : Tendsto (fun n => c n • (f n-g n)) atTop (𝓝 z)) :
    Tendsto (fun n => c n • (anchor q (ε n,f n)-anchor q (ε n,g n)))
      atTop (𝓝 (2*(q:ℂ)*Complex.I*forward q z)) := by
  have u : Tendsto (fun n => c n • ((ε n,f n)-(ε n,g n))) atTop (𝓝 (0,z)) := by
    simpa only [Prod.mk_sub_mk,sub_self,Prod.smul_mk,smul_zero] using!
      (tendsto_const_nhds (x:=(0:ℝ))).prodMk_nhds b
  rw [←anchor_d s]
  exact Averaging.scaled
    ((anchor_cd q (v:=(0,circle q)) zero_lt_one).hasStrictFDerivAt (by norm_num))
    (e.prodMk_nhds i) (e.prodMk_nhds j) u

theorem anchor_active {q L : ℝ} {D : ℝ → State} (s : q^2=3*γ)
    (a : LinearPeriod (circle q) L D) : 2*(q:ℂ)*Complex.I*forward q (D 0)≠0 := by
  have i : q≠0 := by intro r;rw [r] at s;nlinarith [γ_pos]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
    (Complex.ofReal_ne_zero.mpr i)) Complex.I_ne_zero) (active a s)

end Response

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Response.anchor_gap
#print axioms ClosedSimilarity.Limits.Selected.Response.anchor_active
