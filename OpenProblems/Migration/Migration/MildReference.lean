import Migration.MildScale
import Migration.MildForce
import Migration.MildClock
import Migration.MildCover

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
open PhysicalModes GeometricRate Flow ProjectedAngle Evolution HeightWeight HeatBudget
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

open Square

/-- The reference angle is measured on the scale r of the observation.
It need not solve any evolution equation. -/
structure Template (r : ℝ) (q : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ q
  per : Function.Periodic q period
  bend : ∀ x, |rootJet r q 1 x| ≤ 19/10
  slope : ∀ x, |rootJet r q 2 x| ≤ 19/10
  jet : ∀ x, |rootJet r q 3 x| ≤ 3
  drift : ∀ x, |scalarU q x/r^3| ≤ 20

def initialPhase (D : Panel) : ℝ → ℝ → ℝ :=
  liftedPhase (centreDir (D.f ∘ D.run.χ)) (D.f ∘ D.run.χ) D.run.L

/-- A test exclusively on two references. The second reference is closer
to the launch time. The first index remains fixed throughout the window. -/
structure Nearby (D : Panel) (w : ℝ → ℝ) (r K v : ℝ) : Prop where
  ratio : K ≤ 5/4*r
  model : ∀ φ ∈ Icc 0 period, ∃ q, Template r q ∧ ∀ x, iteratedDeriv 1 q x = K*w (x+φ)
  start : ∀ x, |iteratedDeriv 3 (D.initialPhase v) x| ≤ 3*r^3

def Neighbors (P : ℕ → Panel) (k : ℕ → ℝ) (u : ℕ → ℝ → ℝ → ℝ) : Prop :=
  ∀ i ≤ 453, ∀ s ∈ Icc 0 (P i).S, ∀ l ≤ 453, ∀ v ∈ Icc 0 (P l).S,
    (P i).t s ≤ (P l).t v → (P l).t v-(P i).t s ≤ 16^4 * width (k i) →
    Nearby (P l) (u l v) (k i) (k l) v

variable {r K : ℝ} {f q : ℝ → ℝ}

theorem Template.force (t : Template r q) (sf : ContDiff ℝ ∞ f)
    (pf : Function.Periodic f period) (hr : 0 < r) (ru : r ≤ 300)
    (gap : ∀ x, |iteratedDeriv 1 f x - iteratedDeriv 1 q x| ≤ r/40000)
    (top : ∀ x, |iteratedDeriv 3 f x| ≤ 12*r^3) (x : ℝ) :
    |phaseNonlin f x| ≤ 64*r^4 := by
  apply force_cap sf pf t.smooth t.per hr ru t.bend t.slope t.jet t.drift _ _ x
  · intro y
    rw [rootJet,rootJet,pow_one,← sub_div,abs_div,abs_of_pos hr,div_le_iff₀ hr]
    linarith only [gap y]
  · intro y
    rw [rootJet,abs_div,abs_of_pos (pow_pos hr 3),div_le_iff₀ (pow_pos hr 3)]
    exact top y

theorem Template.raw (t : Template r q) (hr : 0 < r) (x : ℝ) :
    |iteratedDeriv 3 q x| ≤ 3*r^3 := by
  have top := t.jet x
  rwa [rootJet,abs_div,abs_of_pos (pow_pos hr 3),div_le_iff₀ (pow_pos hr 3)] at top

theorem transfer_scale {d j u : ℝ} (hk : 0 < K) (h : K ≤ 5/4*r)
    (e : 50000 * |d/K-u| ≤ 1) (b : |j/K^3| / 6 ≤ 1) :
    |d - K*u| ≤ r/40000 ∧ |j| ≤ 12*r^3 := by
  constructor
  · have eq : d - K*u = K*(d/K-u) := by field_simp
    rw [eq,abs_mul,abs_of_pos hk]
    linarith only [h,mul_le_mul_of_nonneg_left e hk.le]
  · rw [abs_div,abs_of_pos (pow_pos hk 3)] at b
    have up : |j| ≤ 6*K^3 :=
      (div_le_iff₀ (pow_pos hk 3)).mp (by linarith only [b])
    have pr : 0 < r := by linarith only [hk,h]
    linarith only [up,pow_le_pow_left₀ hk.le h 3,pow_pos pr 3]

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.Template.force
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.Template.raw
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.transfer_scale
