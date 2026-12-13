import Migration.VariationPlane
import Migration.ContinuationMean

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

variable {H : ℝ} {n : ℕ} {θ : ℝ → ℝ → ℝ → ℝ}
  {r : ℝ → ℝ} {b : ℝ → ℂ}

theorem Jets.radius (p : Jets H n (orbit θ)) (sr : ContDiff ℝ ∞ r) :
    Jets H n (fun z t => radiusFromPhase (r z.1) (θ z.1) t) :=
  (Jets.frozen (sr.comp contDiff_fst) n).mul p.stress.meanXParam.primitiveT.neg.exp

theorem Jets.position (p : Jets H n (orbit θ)) (sr : ContDiff ℝ ∞ r)
    (sb : ContDiff ℝ ∞ b) :
    PlaneJets H n (fun z t => nativeX (b z.1) (r z.1) (θ z.1) t z.2) := by
  have q := p.radius sr
  have v := p.native_velocity.relabel (g := fun z : Plane => (z.1,0))
    (contDiff_fst.prodMk contDiff_const)
  exact ((PlaneJets.frozen (sb.comp contDiff_fst) n).add (v.scale q).time).add
    (p.frame.scale q).space

theorem native_smooth (h : 0≤H) (paths : ∀ s, PhasePath H (θ s))
    (initial : ContDiff ℝ ∞ (fun z : Plane => θ z.1 0 z.2))
    (sr : ContDiff ℝ ∞ r) (sb : ContDiff ℝ ∞ b) :
    ContDiffOn ℝ ∞ (fun z : Plane × ℝ => nativeX (b z.1.1) (r z.1.1) (θ z.1.1) z.2 z.1.2)
      ((univ : Set Plane) ×ˢ Ioo 0 H) :=
  plane_joint (X:=fun z t => nativeX (b z.1) (r z.1) (θ z.1) t z.2)
    (fun n => (family_jets h paths initial n).position sr sb)

theorem runTime_smooth (h : 0≤H) (paths : ∀ s, PhasePath H (θ s))
    (initial : ContDiff ℝ ∞ (fun z : Plane => θ z.1 0 z.2)) (sr : ContDiff ℝ ∞ r) :
    ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => runTime (r z.1) (θ z.1) z.2)
      ((univ : Set ℝ) ×ˢ Ioo 0 H) := by
  have p := joint_smooth (F:=fun z t => runTime (r z.1) (θ z.1) t)
    (fun n => (((family_jets h paths initial n).radius sr).pow 4).primitiveT)
  have q : ContDiff ℝ ∞ (fun z : ℝ × ℝ => ((z.1,(0:ℝ)),z.2)) :=
    (contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd
  exact p.comp q.contDiffOn (fun _ hz => ⟨mem_univ _,hz.2⟩)

end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.native_smooth
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.runTime_smooth
