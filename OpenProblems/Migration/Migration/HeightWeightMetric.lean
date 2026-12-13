import Migration.VariationBundle
import Migration.VariationBoundary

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
open Flow

def speedFamily (X : ℝ → ℝ → ℝ → ℂ) (z : Spacetime) :=
  speed (X z.1 z.2.1) z.2.2

theorem speed_on_clock {H T : ℝ} {θ : ℝ → ℝ → ℝ → ℝ} {r : ℝ → ℝ}
    {b : ℝ → ℂ} {X : ℝ → ℝ → ℝ → ℂ}
    (h : 0 < H) (paths : ∀ s, PhasePath H (θ s))
    (initial : ContDiff ℝ ∞ (fun z : Plane => θ z.1 0 z.2))
    (sr : ContDiff ℝ ∞ r) (hr : ∀ s, 0 < r s)
    (later : ∀ s, T < runTime (r s) (θ s) H)
    (read : ∀ s, ∀ u ∈ Icc 0 H, X s (runTime (r s) (θ s) u) = nativeX (b s) (r s) (θ s) u) :
    ContinuousOn (speedFamily X) (region (Ico 0 T)) := by
  obtain ⟨c,sc,inv⟩ := continuous_clock h paths hr later (runTime_smooth h.le paths initial sr)
  let U := region (Ico 0 T)
  have time : ContinuousOn (fun z : Spacetime => c z.1 z.2.1) U :=
    sc.comp (continuousOn_fst.prodMk continuousOn_snd.fst) (fun _ hz => ⟨hz.1,hz.2.1⟩)
  let u : U → Icc (0:ℝ) H := fun z => ⟨c z.1.1 z.1.2.1,(inv z.1.1 _ z.2.2.1).1⟩
  have cu : Continuous u := (continuousOn_iff_continuous_domRestrict.mp time).subtype_mk _
  have cj := ((family_jets h.le paths initial 0).radius sr).regular.continuous_joint
  have inp : Continuous (fun z : U => ((z.1.1,z.1.2.2),u z)) :=
    (continuous_subtype_val.fst.prodMk continuous_subtype_val.snd.snd).prodMk cu
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply (cj.comp inp).congr
  intro z
  obtain ⟨hc,eq⟩ := inv z.1.1 _ z.2.2.1
  have e := read z.1.1 _ hc
  rw [eq] at e
  change radiusFromPhase (r z.1.1) (θ z.1.1) (c z.1.1 z.1.2.1) =
    speed (X z.1.1 z.1.2.1) z.1.2.2
  rw [e,uniform_native (paths _) (hr _)]

open GeometricRate

variable {γ : ℝ → ℝ → ℂ} {r : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    {X : ℝ → ℝ → ℝ → ℂ}

/-- At launch joint continuity follows from the same solution map and
the one-sided inverse of the strictly increasing clock. -/
theorem speed_of_representation
    (sf : ContDiff ℝ ∞ (Function.uncurry f)) (sr : ContDiff ℝ ∞ r)
    (hr : ∀ s, 0 < r s) (pf : ∀ s, Function.Periodic (f s) period)
    (pg : ∀ s, Function.Periodic (γ s) period)
    (vel : ∀ s x, HasDerivAt (γ s) ((r s:ℂ)*direction (f s x)) x)
    (rep : ∀ s, ∀ {H : ℝ} {θ : ℝ → ℝ → ℝ}, 0 < H → PhasePath H θ → θ 0 = f s →
      ∀ u ∈ Icc 0 H, X s (runTime (r s) θ u) = nativeX (γ s 0) (r s) θ u) :
    ContinuousOn (speedFamily X) (region (Ici 0)) := by
  intro z hz
  let T := z.2.1 + 1
  have hz' : z ∈ region (Ico 0 T) := ⟨hz.1,⟨hz.2.1,lt_add_one _⟩,hz.2.2⟩
  have ht : 0 < T := lt_of_le_of_lt hz.2.1 (lt_add_one _)
  obtain ⟨w,H,θ,sw,near,hH,paths,start,later⟩ := common_launch sf sr hr pf pg vel z.1 ht
  have initial : ContDiff ℝ ∞ (fun a : Plane => θ a.1 0 a.2) := by
    simp only [start]
    exact sf.comp ((sw.comp contDiff_fst).prodMk contDiff_snd)
  have localX : ContinuousOn (speedFamily (X ∘ w)) (region (Ico 0 T)) :=
    speed_on_clock (b:=fun a => γ (w a) 0) hH paths initial (sr.comp sw) (fun a => hr (w a))
      later (fun a => rep _ hH (paths a) (start a))
  have eq : speedFamily X =ᶠ[𝓝 z] speedFamily (X ∘ w) := by
    filter_upwards [continuousAt_fst.eventually near] with y hy
    change speed (X y.1 y.2.1) y.2.2 = speed (X (w y.1) y.2.1) y.2.2
    rw [hy]; rfl
  have sub : 𝓝[region (Ici 0)] z ≤ 𝓝[region (Ico 0 T)] z := by
    apply le_inf nhdsWithin_le_nhds
    apply le_principal_iff.mpr
    have up : ∀ᶠ y in 𝓝 z, y.2.1 < T :=
      continuousAt_snd.fst.eventually (gt_mem_nhds (lt_add_one _))
    filter_upwards [up.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y hy hu
    exact ⟨hu.1,⟨hu.2.1,hy⟩,hu.2.2⟩
  change Tendsto _ _ _
  rw [eq.eq_of_nhds]
  exact Tendsto.congr' (eq.symm.filter_mono nhdsWithin_le_nhds) ((localX z hz').mono_left sub)


end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.speed_of_representation
