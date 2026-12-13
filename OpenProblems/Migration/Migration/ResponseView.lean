import Migration.ResponseIdentity
import Migration.ResponsePartial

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

def clockView (ρ : ℝ → ℝ) (θ : ℝ → ℝ → ℝ → ℝ) : Family :=
  fun z t => runTime (ρ z.1) (θ z.1) t

def planeView (b : ℝ → ℂ) (ρ : ℝ → ℝ) (θ : ℝ → ℝ → ℝ → ℝ) : ComplexFamily :=
  fun z t => nativeX (b z.1) (ρ z.1) (θ z.1) t z.2

/-- Compute the normal variation on the whole closed clock interval by
differentiating at fixed native time, then correcting for the clock. -/
theorem closed_identity (p : Evolution γ r f B A)
    {H : ℝ} {θ : ℝ → ℝ → ℝ → ℝ} {ρ : ℝ → ℝ} {b : ℝ → ℂ} {s : ℝ}
    (h : 0<H) (path : ∀ a, PhasePath H (θ a))
    (initial : ContDiff ℝ ∞ (fun z : Plane => θ z.1 0 z.2))
    (sr : ContDiff ℝ ∞ ρ) (pos : 0 < ρ s)
    (read : ∀ᶠ a in 𝓝 s, ∀ u ∈ Icc 0 H,
      (B a).position (runTime (ρ a) (θ a) u) = nativeX (b a) (ρ a) (θ a) u)
    (c : ℝ) {u : ℝ} (hu : u ∈ Icc 0 H) (x : ℝ) :
    let t := runTime (ρ s) (θ s) u
    let Y := nativeX (b s) (ρ s) (θ s) u
    launchNormal B s t x - c * force ((B s).position t) x =
      inner ℝ (ds (planeView b ρ θ) (s,x) u) (normal Y x) +
        (ds (clockView ρ θ) (s,x) u - c) * force Y x := by
  have jets : Jets H 0 (clockView ρ θ) :=
    (((family_jets h.le path initial 0).radius sr).pow 4).primitiveT
  apply p.change_clock (T:=fun a => runTime (ρ a) (θ a) u)
    (Y:=fun a => nativeX (b a) (ρ a) (θ a) u)
    (read.mono (fun _ ha => ha u hu)) (jets.has_ds (s,x) hu).differentiableAt
  rcases hu.1.eq_or_lt with e|hp
  · right
    rw [←e]
    exact funext (fun a => runTime_zero _ _)
  · exact Or.inl ((runTime_zero _ _).symm.trans_lt ((path s).clock_strict pos hp))

end Evolution

end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Evolution.closed_identity
