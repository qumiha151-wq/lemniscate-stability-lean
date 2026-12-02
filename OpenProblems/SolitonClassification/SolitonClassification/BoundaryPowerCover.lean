import SolitonClassification.AnyStripPole
import SolitonClassification.RamifiedIsolatedContinuation

noncomputable section
open Complex Set Filter Metric
open scoped Topology
namespace ClosedSimilarity.CurvatureStrip
open MeromorphicCurvature

/-- An actual branch on the finite cyclic cover of a punctured disk, compatible
with the specified interior trace. At each nearby interior point one of the
lifts takes the physical value. Local ordinary charts may have poles. -/
def CompatiblePowerCover (a b:ℝ) (U:Set ℂ) (x:ℂ) (f:ℂ→ℂ) : Prop :=
  ∃(q:ℕ) (r:ℝ) (v:ℂ→ℂ),0<q ∧ 0<r ∧
    (∀w:ℂ,w≠0 → ‖w‖<r → ∃g:ℂ→ℂ, MeromorphicNFAt g (x+w^q) ∧
      (v=ᶠ[𝓝 w] fun u=>g (x+u^q)) ∧
      ordinaryResidual a b g=ᶠ[𝓝[≠] (x+w^q)] fun _=>0) ∧
    ∀ᶠ z in 𝓝[U] x,∃w:ℂ,x+w^q=z ∧ v w=f z

/-- A finite-sheeted physical continuation compatible with the interior
trace would give a single ordinary meromorphic germ at its boundary point. -/
theorem CompatiblePowerCover.meromorphic_germ {a b:ℝ} {U:Set ℂ} {x:ℂ} {f:ℂ→ℂ}
    (ap:0<a) (outside:x∉U) (cover:CompatiblePowerCover a b U x f) :
    ∃g:ℂ→ℂ,MeromorphicAt g x ∧ g=ᶠ[𝓝[U] x] f := by
  obtain ⟨q,r,v,qp,rp,charts,lifts⟩:=cover
  obtain ⟨G,mG,eq⟩:=RamifiedBounded.isolated_finite_branch_descends qp ap x v rp charts
  obtain ⟨d,dp,small⟩:=Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp eq)
  refine ⟨G,mG,?_⟩
  filter_upwards [lifts,eventually_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (Metric.ball_mem_nhds x (pow_pos dp q))] with z lift hz hdist
  obtain ⟨w,atZ,matchV⟩:=lift
  have wn : w≠0 := by
    intro zero
    rw [zero,zero_pow qp.ne',add_zero] at atZ
    exact outside (atZ ▸ hz)
  have near : ‖w‖^q<d^q := by
    change dist z x<d^q at hdist
    simpa [←atZ,dist_eq_norm] using hdist
  have wsmall : dist w 0<d := by
    rw [dist_zero_right]
    exact lt_of_not_ge (fun h=>near.not_ge (pow_le_pow_left₀ dp.le h _))
  have ev:=small wsmall wn
  change v w=G (x+w^q) at ev
  rw [atZ] at ev
  exact ev.symm.trans matchV

end ClosedSimilarity.CurvatureStrip
#print axioms ClosedSimilarity.CurvatureStrip.CompatiblePowerCover.meromorphic_germ
