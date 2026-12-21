import PenalizedMigration.Carrier.CommonDuration
import PenalizedMigration.Carrier.WeakMigration

/-! # Uniform persistence of all earlier time slices for small physical penalties of either sign -/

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

/-- Uniform two-sided control of images up to the prescribed physical time.
The initial parametrization is kept exactly. -/
def Stable (T : ℝ) (Y : ℝ → ℝ → ℂ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ γ : ℝ in 𝓝 0, ∃ F : ℝ → ℝ → ℂ,
    Physical T γ F ∧ F 0 = Y 0 ∧
      ∀ s ∈ Icc 0 T, Gap.Near (F s) (Y s) ε ∧ Gap.Near (Y s) (F s) ε

theorem Stable.terminal {T : ℝ} {Y : ℝ → ℝ → ℂ} (k : Stable T Y) (t : 0 < T) :
    Gap.Penalty.Approximation T (Y 0) (Y T) := by
  intro ε d
  filter_upwards [(k ε d).filter_mono nhdsWithin_le_nhds] with γ m
  obtain ⟨F,f,i,j⟩ := m
  exact ⟨F,f,i,(j T (right_mem_Icc.mpr t.le)).1⟩

theorem Family.stable (p : Family h m θ A M) (hh : 0 < h) (i : ∃ n : ℤ, m = (n:ℝ))
    {r : ℝ} (hr : 0 < r) {Y : ℝ → ℝ → ℂ} (f : Function.Periodic (Y 0) period)
    (k : ∀ x, HasDerivAt (Y 0) ((r:ℂ)*direction (θ 0 x)) x)
    {T : ℝ} (u : 0 < T) (j : T < elapsed (scaleR r (A 0) (M 0)) h)
    (b : ∀ s ∈ Icc 0 T, ∃ t ∈ Icc 0 h, elapsed (scaleR r (A 0) (M 0)) t = s ∧
      nativeX (Y 0 0) r θ t = Y s) : Stable T Y := by
  intro ε d
  have z : Tendsto (fun γ : ℝ => γ * r^2) (𝓝 0) (𝓝 0) := by
    simpa only [id_eq,zero_mul] using (tendsto_id : Tendsto (fun γ : ℝ => γ) (𝓝 0) (𝓝 0)).mul_const (r^2)
  filter_upwards [z.eventually (p.common hh i hr f k u j d)] with γ g
  obtain ⟨F,c,a,w⟩ := g
  rw [mul_div_cancel_right₀ γ (pow_ne_zero 2 hr.ne')] at c
  refine ⟨F,c,a,fun s l => ?_⟩
  obtain ⟨t,jt,e,o⟩ := b s l
  rw [← o]
  exact w s l t jt e

end Winding

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Winding.Stable.terminal
#print axioms MigrationGeometry.Carrier.Winding.Family.stable
