import Migration.ResponseFrame
import Migration.ResponseView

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

open Flow GeometricRate
open Flow.SmoothPeriodicImmersion

variable {γ : ℝ → ℝ → ℂ} {r : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
  {B : Members} {A : ℝ → ℝ → ℝ → ℝ}

namespace Evolution

theorem continuous_native_change (p : Evolution γ r f B A)
    {H : ℝ} {θ : ℝ → ℝ → ℝ → ℝ} {ρ : ℝ → ℝ} {b : ℝ → ℂ} {s : ℝ}
    (h : 0<H) (path : ∀ a, PhasePath H (θ a))
    (initial : ContDiff ℝ ∞ (fun z : Plane => θ z.1 0 z.2))
    (sr : ContDiff ℝ ∞ ρ) (sb : ContDiff ℝ ∞ b) (pos : 0 < ρ s)
    (read : ∀ᶠ a in 𝓝 s, ∀ u ∈ Icc 0 H,
      (B a).position (runTime (ρ a) (θ a) u) = nativeX (b a) (ρ a) (θ a) u)
    (c : ℝ) :
    Continuous (fun z : Icc (0:ℝ) H × ℝ =>
      launchNormal B s (runTime (ρ s) (θ s) z.1) z.2 -
        c * force ((B s).position (runTime (ρ s) (θ s) z.1)) z.2) := by
  have jet := family_jets h.le path initial 0
  have jp : PlaneJets H 0 (planeView b ρ θ) := jet.position sr sb
  have jt : Jets H 0 (clockView ρ θ) := ((jet.radius sr).pow 4).primitiveT
  have map : Continuous (fun z : Icc (0:ℝ) H × ℝ => ((s,z.2),z.1)) :=
    (continuous_const.prodMk continuous_snd).prodMk continuous_fst
  have lift : Continuous (fun z : Icc (0:ℝ) H × ℝ => ((z.1:ℝ),z.2)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have cn := (native_normal_cont (path s) pos (b s)).comp lift
  have cf := (native_force_cont (path s) pos (b s)).comp lift
  have dp := jp.ds.continuous.comp map
  have dt := jt.ds.regular.continuous_joint.comp map
  exact ((dp.inner (𝕜:=ℝ) cn).add ((dt.sub (continuous_const (y:=c))).mul cf)).congr
    (fun z => (p.closed_identity h path initial sr pos read c z.1.property z.2).symm)

end Evolution

end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Evolution.continuous_native_change
