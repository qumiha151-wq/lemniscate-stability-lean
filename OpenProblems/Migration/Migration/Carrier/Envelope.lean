import Migration.Carrier.CompactSlice

/-! # A differentiable maximum with possibly nonunique maximizers -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
variable {E : Type} [TopologicalSpace E] {K : Set E} {f : E → ℝ} {g : ℝ → E → ℝ}
  {s : E} {M d : ℝ}

theorem peak_upper {ε : ℝ} (p : 0 < ε) (c : Continuous f)
    (v : ∀ r ∈ K, ContinuousAt (Function.uncurry g) (0,r))
    (h : IsCompact K) (b : ∀ r ∈ K, f r ≤ M)
    (u : ∀ r ∈ K, f r = M → g 0 r = d) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ r ∈ K, f r + t*g t r ≤ M + t*d + ε*|t| := by
  suffices x : ∀ᶠ t in 𝓝 (0:ℝ), ∀ r ∈ K, r ∈ K → f r + t*g t r ≤ M + t*d + ε*|t| by
    filter_upwards [x] with t i r y
    exact i r y y
  apply slice h
  intro r k
  rcases (b r k).eq_or_lt with e|e
  · have q := ((v r k).sub (continuousAt_const (y := d))).abs
    have a : |Function.uncurry g (0,r) - d| < ε := by
      change |g 0 r - d| < ε
      rw [u r k e,sub_self,abs_zero]; exact p
    filter_upwards [q.eventually (gt_mem_nhds a)] with z l w
    change |g z.1 z.2 - d| < ε at l
    have i := mul_le_mul_of_nonneg_right l.le (abs_nonneg z.1)
    rw [← abs_mul] at i
    linarith [(le_abs_self _).trans i,b z.2 w]
  have a : ContinuousAt (fun z : ℝ × E => f z.2 + z.1*g z.1 z.2) (0,r) :=
    (c.comp continuous_snd).continuousAt.add (continuousAt_fst.mul (v r k))
  have l : f (0,r).2 + (0:ℝ)*g 0 r < M + (0:ℝ)*d + ε*|0| := by simpa
  have j : ContinuousAt (fun z : ℝ × E => M + z.1*d + ε*|z.1|) (0,r) :=
    (continuous_const.add (continuous_fst.mul continuous_const)).continuousAt.add
      (continuous_const.mul continuous_fst.abs).continuousAt
  filter_upwards [a.eventually_lt j l] with z m _
  exact m.le

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.peak_upper
