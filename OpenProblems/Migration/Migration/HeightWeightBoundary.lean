import Migration.HeightWeightMoment
import Migration.HeightWeightPath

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


open Evolution HeightWeight

theorem FromLaunch.moment_continuous (p : FromLaunch γ r f B A)
    (sf : ContDiff ℝ ∞ (Function.uncurry f)) (sr : ContDiff ℝ ∞ r)
    (hr : ∀ s, 0 < r s) (pf : ∀ s, Function.Periodic (f s) PhysicalModes.period)
    (pg : ∀ s, Function.Periodic (γ s) PhysicalModes.period)
    (vel : ∀ s x, HasDerivAt (γ s) ((r s:ℂ)*direction (f s x)) x)
    {t : ℝ → ℝ} (ct : ContinuousOn t (Ici 0)) (t0 : 0 ≤ t 0)
    (pos : ∀ s, 0 < s → 0 < t s)
    (α T : ℝ) :
    ContinuousOn (fun a => moment α (observed B t a)) (Icc 0 T) := by
  let U := (Icc (0:ℝ) T) ×ˢ (univ : Set ℝ)
  let g := fun z : ℝ × ℝ => (z.1,t z.1,z.2)
  have cg : ContinuousOn g U :=
    continuousOn_fst.prodMk ((ct.comp continuousOn_fst (fun _ hz => hz.1.1)).prodMk continuousOn_snd)
  have mg : MapsTo g U (region (Ici 0)) := by
    intro z hz
    refine ⟨mem_univ _,?_,mem_univ _⟩
    change 0 ≤ t z.1
    rcases hz.1.1.eq_or_lt with e|l
    · rwa [←e]
    · exact (pos _ l).le
  have cm := speed_of_representation (X:=fun a => (B a).position) sf sr hr pf pg vel
    (fun a => (p.orbits a).realize)
  have cy := Complex.continuous_im.comp_continuousOn (p.joint.comp cg mg)
  have cw := Real.continuous_exp.comp_continuousOn ((continuousOn_const (c:=α)).mul cy)
  apply continuousOn_intervalIntegral_on_closed_slab
  exact (cw.mul (cm.comp cg mg)).mono (fun _ hz => ⟨hz.1,mem_univ _⟩)

end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.FromLaunch.moment_continuous
