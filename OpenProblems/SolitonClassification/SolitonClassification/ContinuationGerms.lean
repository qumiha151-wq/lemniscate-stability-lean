import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Connected

noncomputable section
open Complex Set Filter
open scoped Topology
namespace ClosedSimilarity.CurvatureContinuation

/-- A family of admissible normalized meromorphic germs. Admission depends
only on the germ at the point, not on the chosen total function. -/
structure GermFamily where
  admits : ℂ → (ℂ→ℂ) → Prop
  congr : ∀{x f g},admits x f → f=ᶠ[𝓝 x] g → admits x g
  normal : ∀{x f},admits x f → MeromorphicNFAt f x

/-- Each admissible germ on the disk extends as an admissible germ at every
point on that same disk. The disk is common to all sheets. -/
def GermFamily.hasUniformDisks (A:GermFamily) : Prop :=
  ∀x:ℂ, ∃r:ℝ,0<r ∧ ∀y∈Metric.ball x r,∀f:ℂ→ℂ,A.admits y f →
    ∃F:ℂ→ℂ,(∀z∈Metric.ball x r,A.admits z F) ∧ f=ᶠ[𝓝 y] F

/-- Identity of normalized meromorphic germs propagates across a connected
domain even if there are poles in the domain. -/
theorem normalized_identity_on {U:Set ℂ} (connected:IsPreconnected U) {f g:ℂ→ℂ}
    (nf:∀z∈U,MeromorphicNFAt f z) (ng:∀z∈U,MeromorphicNFAt g z)
    {y:ℂ} (hy:y∈U) (eq:f=ᶠ[𝓝 y] g) : Set.EqOn f g U := by
  have md : MeromorphicOn (fun z=>f z-g z) U := fun z hz=>(nf z hz).meromorphicAt.sub (ng z hz).meromorphicAt
  have iy : meromorphicOrderAt (fun z=>f z-g z) y=⊤ :=
    meromorphicOrderAt_eq_top_iff.mpr ((eq.filter_mono nhdsWithin_le_nhds).mono (fun _ e=>sub_eq_zero.mpr e))
  intro z hz
  have iz : meromorphicOrderAt (fun z=>f z-g z) z=⊤ := by
    by_contra ne
    exact (md.meromorphicOrderAt_ne_top_of_isPreconnected connected hz hy ne) iy
  exact (((nf z hz).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds (ng z hz)).mp
    ((meromorphicOrderAt_eq_top_iff.mp iz).mono (fun _ e=>sub_eq_zero.mp e))).eq_of_nhds


end ClosedSimilarity.CurvatureContinuation
