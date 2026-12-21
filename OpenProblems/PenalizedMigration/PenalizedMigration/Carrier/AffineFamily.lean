import PenalizedMigration.Carrier.WindingEvolution

/-! # The coupled solution retains the same real angle jump at every time -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
open MigrationGeometry.RestartDuhamel
open PhysicalModes AngularReality AngleRecovery Charge
namespace Winding
set_option maxHeartbeats 425000
variable {h : ℝ} {hh : 0 < h}
open Parametric GeometricRate
variable {m : ℝ} {θ : ℝ → ℝ → ℝ} {A : ℝ → ℝ → ℝ → ℝ} {M : ℝ → ℝ → ℝ}

theorem linear_regular (h m : ℝ) : Regular h (fun z _ => m*z.2) := by
  refine ⟨fun z => (m*z.2) • ContinuousMap.const (Icc (0:ℝ) h) (1:ℝ),
    (contDiff_const.mul contDiff_snd).smul contDiff_const,fun z t => ?_⟩
  exact mul_one _

structure Family (h m : ℝ) (θ : ℝ → ℝ → ℝ)
    (A : ℝ → ℝ → ℝ → ℝ) (M : ℝ → ℝ → ℝ) : Prop where
  phase : Regular h (orbit A)
  coeff : Regular h (scalarPath M)
  free : ∀ t ∈ Icc 0 h, A 0 t = θ t ∧ M 0 t = 0
  start : ∀ a, A a 0 = θ 0
  parameter : (fun a => M a 0) =ᶠ[𝓝 0] id
  smooth : ∀ a t, ContDiff ℝ ∞ (A a t)
  jump : ∀ a t x, A a t (x+period) = A a t x + m*period
  flow : ∀ a t, t ∈ Ioo 0 h →
    (∀ x, HasDerivAt (fun u => A a u x) (Charge.rate (A a t) (M a t) x) t) ∧
    HasDerivAt (M a) (-2*M a t*Charge.drift (A a t) (M a t)) t

theorem family {z : State h} {f : ℝ → ℝ} {pf : Function.Periodic f period}
    {sf : ContDiff ℝ ∞ f}
    (b : Solution hh m (start (realData f pf sf) 0) z)
    (j : ∀ t ∈ Icc 0 h, angle m (nativePhase hh z.1 t) = θ t ∧ amount hh z t = 0) :
    ∃ A M, Family h m θ A M := by
  obtain ⟨Z,μ,k,l,q,r,t,s,u,_⟩ := perturb b
  let V := fun a w => angle m (nativePhase hh (Z a).1 w)
  let B := fun a => amount hh (Z a)
  refine ⟨V,B,r.add (linear_regular h m),t,?_,?_,?_,
    fun a w => smooth_angle m (s a w),fun a w => seam m (angle_periodic hh (Z a).1 w),
    fun a _ h' => (q a).lifted (s a) h'⟩
  · intro w i
    unfold V B
    rw [l]
    exact j _ i
  · intro a
    unfold V
    rw [(u a).1,← b.initial.1]
    exact (j 0 ⟨le_rfl,hh.le⟩).1
  filter_upwards [k] with a e
  exact (u a).2.trans e

end Winding

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Winding.family
