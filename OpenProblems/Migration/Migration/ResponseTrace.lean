import Migration.ResponseNative
import Migration.ResponseJacobi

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

/-- The physical Jacobi field extends jointly in time and label up to
launch, including any fixed correction for the observation clock. -/
theorem response_continuous (p : Evolution γ r f B A)
    (sf : ContDiff ℝ ∞ (Function.uncurry f)) (sr : ContDiff ℝ ∞ r)
    (sb : ContDiff ℝ ∞ (fun s => γ s 0))
    (hr : ∀ s, 0 < r s) (pf : ∀ s, Function.Periodic (f s) PhysicalModes.period)
    (pg : ∀ s, Function.Periodic (γ s) PhysicalModes.period)
    (vel : ∀ s x, HasDerivAt (γ s) ((r s:ℂ)*direction (f s x)) x)
    (s c : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    ContinuousOn (Function.uncurry (response B c s)) ((Icc 0 T : Set ℝ) ×ˢ univ) := by
  obtain ⟨w,H,θ,sw,near,h,path,start,later⟩ :=
    common_launch sf sr hr pf pg vel s (show 0 < T+1 by positivity)
  let ρ := r ∘ w
  let b := fun a => γ (w a) 0
  have initial : ContDiff ℝ ∞ (fun z : Plane => θ z.1 0 z.2) := by
    simp only [start]
    exact sf.comp ((sw.comp contDiff_fst).prodMk contDiff_snd)
  have read : ∀ᶠ a in 𝓝 s, ∀ u ∈ Icc 0 H,
      (B a).position (runTime (ρ a) (θ a) u) = nativeX (b a) (ρ a) (θ a) u := by
    filter_upwards [near] with a ha
    have e := (p.orbits (w a)).realize h (path a) (start a)
    change w a = a at ha
    unfold ρ b
    simp only [Function.comp_apply,ha] at e ⊢
    exact e
  have nc := p.continuous_native_change h path initial (sr.comp sw) (sb.comp sw)
    (hr (w s)) read c
  obtain ⟨d,cd,inv⟩ := continuous_clock h path (fun a => hr (w a)) later
    (runTime_smooth h.le path initial (sr.comp sw))
  let U := (Icc 0 T : Set ℝ) ×ˢ (univ : Set ℝ)
  have mem (z : U) : z.1.1 ∈ Ico (0:ℝ) (T+1) :=
    ⟨z.2.1.1,z.2.1.2.trans_lt (lt_add_one _)⟩
  let u : U → Icc (0:ℝ) H := fun z => ⟨d s z.1.1,(inv s _ (mem z)).1⟩
  have cu : Continuous u := by
    have l : Continuous (fun z : U => d s z.1.1) :=
      cd.comp_continuous (continuous_const.prodMk continuous_subtype_val.fst)
        (fun z => ⟨mem_univ _,mem z⟩)
    exact l.subtype_mk _
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply (nc.comp (cu.prodMk continuous_subtype_val.snd)).congr
  intro z
  change response B c s (runTime (r (w s)) (θ s) (d s z.1.1)) z.1.2 = response B c s z.1.1 z.1.2
  rw [(inv s _ (mem z)).2]

theorem response_initial (p : Evolution γ r f B A) (s c x : ℝ) :
    response B c s 0 x =
      inner ℝ (deriv (fun a => γ a x) s) (normal (γ s) x) - c * force (γ s) x := by
  have eq (a : ℝ) : (B a).position 0 = γ a := ((p.orbits a).motion 1 zero_lt_one).2.1
  simp only [response,launchNormal,launchField,eq]

end Evolution

end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Evolution.response_continuous
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Evolution.response_initial
