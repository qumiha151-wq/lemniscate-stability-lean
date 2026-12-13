import Migration.VariationClock
import Migration.VariationPosition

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

abbrev Spacetime := ℝ × (ℝ × ℝ)

def region (U : Set ℝ) : Set Spacetime := univ ×ˢ (U ×ˢ univ)

def positionFamily (X : ℝ → ℝ → ℝ → ℂ) (z : Spacetime) : ℂ := X z.1 z.2.1 z.2.2

/-- At a fixed physical observation time the native times of the family may
be different. This composition includes the evolving absolute base point. -/
theorem on_common_clock {H T : ℝ} {θ : ℝ → ℝ → ℝ → ℝ} {r : ℝ → ℝ}
    {b : ℝ → ℂ} {X : ℝ → ℝ → ℝ → ℂ}
    (h : 0≤H) (paths : ∀ s, PhasePath H (θ s))
    (initial : ContDiff ℝ ∞ (fun z : Plane => θ z.1 0 z.2))
    (sr : ContDiff ℝ ∞ r) (sb : ContDiff ℝ ∞ b) (hr : ∀ s, 0 < r s)
    (later : ∀ s, T < runTime (r s) (θ s) H)
    (read : ∀ s, ∀ u ∈ Icc 0 H, X s (runTime (r s) (θ s) u) = nativeX (b s) (r s) (θ s) u) :
    ContDiffOn ℝ ∞ (positionFamily X) (region (Ioo 0 T)) := by
  obtain ⟨c,sc,inv⟩ := family_clock paths hr later (runTime_smooth h paths initial sr)
  have time : ContDiffOn ℝ ∞ (fun z : Spacetime => c z.1 z.2.1) (region (Ioo 0 T)) :=
    sc.comp (contDiffOn_fst.prodMk contDiffOn_snd.fst) (fun _ hz => ⟨hz.1,hz.2.1⟩)
  have inputs : ContDiffOn ℝ ∞ (fun z : Spacetime => ((z.1,z.2.2),c z.1 z.2.1))
      (region (Ioo 0 T)) :=
    (contDiffOn_fst.prodMk contDiffOn_snd.snd).prodMk time
  apply ((native_smooth h paths initial sr sb).comp inputs
    (fun z hz => ⟨mem_univ _,(inv z.1 _ hz.2.1).1⟩)).congr
  intro z hz
  obtain ⟨hc,eq⟩ := inv z.1 _ hz.2.1
  have e := read z.1 _ (Ioo_subset_Icc_self hc)
  rw [eq] at e
  exact congrFun e z.2.2

end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.on_common_clock
