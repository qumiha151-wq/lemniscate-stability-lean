import SolitonClassification.RamifiedIsolatedContinuation
import Mathlib.RingTheory.RootsOfUnity.Complex

noncomputable section
open Complex Set Filter Metric
open scoped Topology
namespace ClosedSimilarity.CurvatureContinuation
open MeromorphicCurvature RamifiedBounded RamifiedCurvature

theorem deck_tendsto {q:ℕ} (hq:0<q) {η:ℂ} (he:η^q=1) :
    Tendsto (fun w:ℂ=>η*w) (𝓝[≠] 0) (𝓝[≠] 0) := by
  have nz : η≠0 := by rintro rfl;simp [zero_pow hq.ne'] at he
  have t : Tendsto (fun w:ℂ=>η*w) (𝓝 0) (𝓝 0) := by
    simpa only [mul_zero] using (show ContinuousAt (fun w:ℂ=>η*w) 0 by fun_prop).tendsto
  exact tendsto_nhdsWithin_iff.mpr ⟨t.mono_left nhdsWithin_le_nhds,
    eventually_mem_nhdsWithin.mono (fun _ hw=>mul_ne_zero nz hw)⟩

theorem deck_germ_of_descent {q:ℕ} (hq:0<q) {s₀:ℂ} {f G:ℂ→ℂ}
    (eq:f=ᶠ[𝓝[≠] (0:ℂ)] fun w=>G (s₀+w^q)) {η:ℂ} (he:η^q=1) :
    (fun z=>f (η*z))=ᶠ[𝓝[≠] (0:ℂ)] f := by
  filter_upwards [eq,(deck_tendsto hq he).eventually eq] with w h j
  simpa only [mul_pow,he,one_mul] using j.trans (by simpa only [mul_pow,he,one_mul] using h.symm)

/-- If different points in one orbit really represent different curvature
germs, its cyclic covering degree is one. -/
theorem faithful_orbit_degree_one {q:ℕ} (hq:0<q) {a b:ℝ} (ap:0<a)
    (s₀:ℂ) (f:ℂ→ℂ) {r:ℝ} (hr:0<r)
    (charts : ∀w:ℂ,w≠0 → ‖w‖<r → ∃k:ℂ→ℂ, MeromorphicNFAt k (s₀+w^q) ∧
        (f=ᶠ[𝓝 w] fun z=>k (s₀+z^q)) ∧ ordinaryResidual a b k=ᶠ[𝓝[≠] (s₀+w^q)] fun _=>0)
    (faithful : ∀η:ℂ,η^q=1 → ∀w:ℂ,w≠0 → ‖w‖<r →
      ((fun z=>f (η*z))=ᶠ[𝓝 w] f) → η=1) : q=1 := by
  obtain ⟨G,_,eq⟩ := isolated_finite_branch_descends hq ap s₀ f hr charts
  by_contra ne
  have two : 1<q := by omega
  have pr := Complex.isPrimitiveRoot_exp q hq.ne'
  let η := Complex.exp (2*Real.pi*Complex.I/q)
  have eη : η^q=1 := pr.pow_eq_one
  have nη : η≠1 := pr.ne_one two
  have deck := deck_germ_of_descent hq eq eη
  have germs : ∀ᶠ w in 𝓝[≠] (0:ℂ),(fun z=>f (η*z))=ᶠ[𝓝 w] f :=
    eventually_nhdsNE_eventually_nhds_iff.mpr deck
  have cond : ∀ᶠ w in 𝓝[≠] (0:ℂ),‖w‖<r := by
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (ball_mem_nhds (0:ℂ) hr)] with w hw
    simpa only [mem_ball,dist_zero_right] using hw
  obtain ⟨w,hg,hw,nw⟩ := (germs.and (cond.and eventually_mem_nhdsWithin)).exists
  exact nη (faithful η eη w nw hw hg)

#print axioms faithful_orbit_degree_one
end ClosedSimilarity.CurvatureContinuation
