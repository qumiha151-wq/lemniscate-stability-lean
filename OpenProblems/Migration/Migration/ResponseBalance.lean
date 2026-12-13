import Migration.ResponseTrace
import Migration.ResponseMetric
import Migration.ResponseEnergy
import Migration.ResponseAngular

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

/-- Squared L² norm with physical arclength measure. -/
def mass (B : Members) (c s t : ℝ) :=
  ∫ x in (0:ℝ)..PhysicalModes.period, (response B c s t x)^2 * speed ((B s).position t) x

def form (B : Members) (c s t : ℝ) :=
  let Y := (B s).position t
  let Z := response B c s t
  let S := scalarArcJet Y Z
  ∫ x in (0:ℝ)..PhysicalModes.period, NormalJacobi.reducedForm (curvature Y x)
    (curvatureGradient Y x) (Z x) (S 1 x) (S 2 x) * speed Y x

theorem mass_continuous (p : Evolution γ r f B A)
    (sf : ContDiff ℝ ∞ (Function.uncurry f)) (sr : ContDiff ℝ ∞ r)
    (sb : ContDiff ℝ ∞ (fun s => γ s 0))
    (hr : ∀ s, 0 < r s) (pf : ∀ s, Function.Periodic (f s) PhysicalModes.period)
    (pg : ∀ s, Function.Periodic (γ s) PhysicalModes.period)
    (vel : ∀ s x, HasDerivAt (γ s) ((r s:ℂ)*direction (f s x)) x)
    (s c : ℝ) {T : ℝ} (hT : 0 ≤ T) : ContinuousOn (mass B c s) (Icc 0 T) := by
  have d := p.response_continuous sf sr sb hr pf pg vel s c hT
  have m := p.speed_continuous s (pg s) (hr s) (pf s)
    (sf.comp ((contDiff_const (c:=s)).prodMk contDiff_id)) (vel s)
  apply continuousOn_intervalIntegral_on_closed_slab
  exact ((d.pow 2).mul (m.mono (fun _ hz => ⟨hz.1.1,hz.2⟩))).mono
    (fun _ hz => ⟨hz.1,mem_univ _⟩)

theorem mass_rate (p : Evolution γ r f B A) (s c : ℝ) {t : ℝ} (ht : 0<t) :
    HasDerivAt (mass B c s) (2*form B c s t) t := by
  obtain ⟨C,sm,flow,per,periodic,eq⟩ := p.response_family s c (half_pos ht)
  have h : t ∈ Ioi (t/2) := half_lt_self ht
  have rate := physicalLaunchEnergy_gauged_hasDerivAt C isOpen_univ sm (fun a _ => flow a)
    (mem_univ s) h (fun a _ => by rw [per]; exact periodic a _ h)
  have he : mass B c s =ᶠ[𝓝 t] (fun v => 2 * physicalLaunchEnergy C s v) := by
    filter_upwards [isOpen_Ioi.mem_nhds h] with v hv
    unfold physicalLaunchEnergy mass
    rw [per,(eq v hv).1,(eq v hv).2.2,←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    ring
  apply ((rate.const_mul 2).congr_of_eventuallyEq he).congr_deriv
  simp only [materialJacobiForm,form,per,(eq t h).1,(eq t h).2.2]

end Evolution

end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Evolution.mass_continuous
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Evolution.mass_rate
