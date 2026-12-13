import Migration.VariationPhysical
import Migration.VariationCommon
import Migration.ContinuationOrbit

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel
open Filter
open scoped Topology
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false


open PhysicalModes
namespace AngleRecovery

namespace Parametric

open GeometricRate

variable {γ : ℝ → ℝ → ℂ} {r : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    {X : ℝ → ℝ → ℝ → ℂ}

/-- Smoothness is a consequence of the native representation. No parameter
regularity or continuity of the selected solutions is assumed. -/
theorem smooth_of_representation
    (sf : ContDiff ℝ ∞ (Function.uncurry f)) (sr : ContDiff ℝ ∞ r)
    (sb : ContDiff ℝ ∞ (fun s => γ s 0))
    (hr : ∀ s, 0 < r s) (pf : ∀ s, Function.Periodic (f s) period)
    (pg : ∀ s, Function.Periodic (γ s) period)
    (vel : ∀ s x, HasDerivAt (γ s) ((r s:ℂ)*direction (f s x)) x)
    (rep : ∀ s, ∀ {H : ℝ} {θ : ℝ → ℝ → ℝ}, 0 < H → PhasePath H θ → θ 0 = f s →
      ∀ u ∈ Icc 0 H, X s (runTime (r s) θ u) = nativeX (γ s 0) (r s) θ u) :
    ContDiffOn ℝ ∞ (positionFamily X) (region (Ioi 0)) := by
  intro z hz
  let T := z.2.1 + 1
  have hz' : z ∈ region (Ioo 0 T) := ⟨hz.1,⟨hz.2.1,lt_add_one _⟩,hz.2.2⟩
  have ht : 0 < T := lt_trans hz.2.1 (lt_add_one _)
  obtain ⟨w,H,θ,sw,near,hH,paths,start,later⟩ := common_launch sf sr hr pf pg vel z.1 ht
  have initial : ContDiff ℝ ∞ (fun a : Plane => θ a.1 0 a.2) := by
    simp only [start]
    exact sf.comp ((sw.comp contDiff_fst).prodMk contDiff_snd)
  have localX : ContDiffOn ℝ ∞ (positionFamily (X ∘ w)) (region (Ioo 0 T)) :=
    on_common_clock hH.le paths initial (sr.comp sw) (sb.comp sw) (fun a => hr (w a))
      later (fun a => rep _ hH (paths a) (start a))
  have op : IsOpen (region (Ioo 0 T)) := isOpen_univ.prod (isOpen_Ioo.prod isOpen_univ)
  have eq : positionFamily X =ᶠ[𝓝 z] positionFamily (X ∘ w) := by
    filter_upwards [continuousAt_fst.eventually near] with y hy
    change X y.1 y.2.1 y.2.2 = X (w y.1) y.2.1 y.2.2
    rw [hy]; rfl
  exact (((localX z hz').contDiffAt (op.mem_nhds hz')).congr_of_eventuallyEq eq).contDiffWithinAt

/-- Closed constant-speed initial curves with a periodic angle lift generate
one jointly smooth physical family for every positive time. -/
theorem global_family
    (sf : ContDiff ℝ ∞ (Function.uncurry f)) (sr : ContDiff ℝ ∞ r)
    (sb : ContDiff ℝ ∞ (fun s => γ s 0))
    (hr : ∀ s, 0 < r s) (pf : ∀ s, Function.Periodic (f s) period)
    (pg : ∀ s, Function.Periodic (γ s) period)
    (vel : ∀ s x, HasDerivAt (γ s) ((r s:ℂ)*direction (f s x)) x) :
    ∃ (X : ℝ → ℝ → ℝ → ℂ) (A : ℝ → ℝ → ℝ → ℝ), (∀ s, CompleteOrbit (γ s) (r s) (f s) (X s) (A s)) ∧
      ContDiffOn ℝ ∞ (positionFamily X) (region (Ioi 0)) := by
  have each (s : ℝ) := complete_orbit (pg s) (hr s) (pf s)
    (sf.comp ((contDiff_const (c:=s)).prodMk contDiff_id)) (vel s)
  choose Y A orb using each
  exact ⟨Y,A,orb,smooth_of_representation sf sr sb hr pf pg vel (fun s => (orb s).realize)⟩

end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.smooth_of_representation
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.global_family
