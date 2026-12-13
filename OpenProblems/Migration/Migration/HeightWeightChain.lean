import Migration.HeightWeightSegment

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

theorem Segment.chain {Y Z : ℕ → ℝ → ℂ} {d : ℕ → ℝ} {n : ℕ}
    (pieces : ∀ j ≤ n, Segment (Y j) (Z j) (d j))
    (joint : ∀ j < n, moment 320000 (Y (j+1)) ≤ moment 320000 (Z j)) :
    Segment (Y 0) (Z n) (∑ j ∈ Finset.range (n+1), d j) := by
  induction n with
  | zero => simpa using pieces 0 le_rfl
  | succ n ih =>
    rw [Finset.sum_range_succ]
    exact (ih (fun j h => pieces j (by omega)) (fun j h => joint j (by omega))).trans
      (pieces _ le_rfl) (joint n (by omega))

/-- A finite chain pays the height loss just once, independent of its size. -/
theorem Segment.below {Y Z : ℝ → ℂ} {d R : ℝ} (p : Segment Y Z d)
    (c : Continuous Y) (pr : 0 ≤ R) (un : ∀ x, speed Y x = R)
    (len : PhysicalModes.period * R ≤ 60) (top : ∀ x, (Y x).im ≤ -(7/1000))
    (total : d ≤ 1/200000) (x : ℝ) : (Z x).im < -(1/1000) := by
  have m := HeightWeight.start (α:=320000) (by norm_num) pr un c top
  apply numerical (y:=(Z x).im) (le_refl (-(7/1000))) total len
  rw [show (320000:ℝ)*600 + 400*600^2 = 336000000 by norm_num]
  exact (p.finish x).trans (mul_le_mul_of_nonneg_left (p.grow.trans
    (mul_le_mul_of_nonneg_right m (Real.exp_pos _).le)) (sq_nonneg _))

/-- Each segment may use independent launch parameters and a different
smooth extension outside the segment. Its cost is measured at launch. -/
theorem FromLaunch.segment_of_defect (p : FromLaunch γ r f B A)
    (sb : ContDiff ℝ ∞ (fun s => γ s 0))
    (sf : ContDiff ℝ ∞ (Function.uncurry f)) (sr : ContDiff ℝ ∞ r)
    (hr : ∀ s, 0 < r s) (pf : ∀ s, Function.Periodic (f s) PhysicalModes.period)
    (pg : ∀ s, Function.Periodic (γ s) PhysicalModes.period)
    (vel : ∀ s x, HasDerivAt (γ s) ((r s:ℂ)*direction (f s x)) x)
    {t : ℝ → ℝ} (ct : ContinuousOn t (Ici 0)) (t0 : 0 ≤ t 0)
    (pos : ∀ s, 0 < s → 0 < t s) (sm : ContDiffOn ℝ ∞ t (Ioi 0))
    {S : ℝ} (hs : 0 < S)
    (bend : ∀ a ∈ Ioc 0 S, jetEn 1 (f a) ≤ 400^2 * r a)
    {L : ℝ → ℝ} (cl : ContinuousOn L (Icc 0 S))
    (dl : ∀ a ∈ Ioo 0 S, DifferentiableAt ℝ L a)
    (inc : ∀ a ∈ Ioo 0 S, 0 ≤ deriv L a)
    {P : ℝ → ℝ → ℝ}
    (cp : ∀ a ∈ Ioo 0 S, ContinuousOn (P a) (Icc 0 (t a)))
    (dp : ∀ a ∈ Ioo 0 S, ∀ u ∈ Ioo 0 (t a), DifferentiableAt ℝ (P a) u)
    (source : ∀ a ∈ Ioo 0 S, defectMass γ (deriv t a) a *
      Real.exp (P a (t a) - P a 0) ≤ (deriv L a)^2)
    (spectral : ∀ a ∈ Ioo 0 S, ∀ u ∈ Ioo 0 (t a), 2*form B (deriv t a) a u ≤
        deriv (P a) u * mass B (deriv t a) a u) :
    Segment ((B 0).position (t 0)) ((B S).position (t S)) (L S - L 0) := by
  apply p.segment sf sr hr pf pg vel ct t0 pos sm hs bend cl dl inc
  intro a ha
  exact (p.mass_bound sf sr sb hr pf pg vel a (deriv t a) (pos a ha.1).le
    (cp a ha) (dp a ha) (spectral a ha)).trans (source a ha)

end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Segment.chain
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Segment.below
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.FromLaunch.segment_of_defect
