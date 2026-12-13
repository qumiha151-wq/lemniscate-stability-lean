import Migration.HeightWeightThreshold
import Migration.HeightWeightBoundary
import Migration.HeightWeightBending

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

/-- A total arclength L² cost of five millionths suffices for a strict
negative final height. The input cap on bending is at launch only. -/
theorem FromLaunch.below (p : FromLaunch γ r f B A)
    (sf : ContDiff ℝ ∞ (Function.uncurry f)) (sr : ContDiff ℝ ∞ r)
    (hr : ∀ s, 0 < r s) (pf : ∀ s, Function.Periodic (f s) PhysicalModes.period)
    (pg : ∀ s, Function.Periodic (γ s) PhysicalModes.period)
    (vel : ∀ s x, HasDerivAt (γ s) ((r s:ℂ)*direction (f s x)) x)
    {t : ℝ → ℝ} (ct : ContinuousOn t (Ici 0)) (t0 : t 0 = 0)
    (pos : ∀ s, 0 < s → 0 < t s) (sm : ContDiffOn ℝ ∞ t (Ioi 0))
    {S : ℝ} (hs : 0 < S)
    (bend : ∀ a ∈ Ioc 0 S, jetEn 1 (f a) ≤ 400^2 * r a)
    (len : PhysicalModes.period * r 0 ≤ 60)
    (high : ∀ x, (γ 0 x).im ≤ -(7/1000))
    {L : ℝ → ℝ} (cl : ContinuousOn L (Icc 0 S))
    (dl : ∀ a ∈ Ioo 0 S, DifferentiableAt ℝ L a)
    (inc : ∀ a ∈ Ioo 0 S, 0 ≤ deriv L a)
    (total : L S - L 0 ≤ 1/200000)
    (budget : ∀ a ∈ Ioo 0 S, mass B (deriv t a) a (t a) ≤ (deriv L a)^2) :
    ∀ x, ((B S).position (t S) x).im < -(1/1000) := by
  obtain ⟨D,eq,per,normal⟩ := p.observation sm pos
  have start0 : D.position 0 = γ 0 := by
    rw [eq,observed,t0,((p.orbits 0).motion 1 zero_lt_one).2.1]
  have slice (s : ℝ) : ContDiff ℝ ∞ (f s) :=
    sf.comp ((contDiff_const (c:=s)).prodMk contDiff_id)
  have c0 : Continuous (γ 0) := continuous_iff_continuousAt.mpr (fun x => (vel 0 x).continuousAt)
  have un0 : ∀ x, speed (γ 0) x = r 0 := by
    have d := p.launch_speed 0 (pg 0) (hr 0) (pf 0) (slice 0) (vel 0)
    rwa [((p.orbits 0).motion 1 zero_lt_one).2.1] at d
  have base0 := HeightWeight.start (α:=320000) (by norm_num) (hr 0).le un0 c0 high
  rw [←start0] at base0
  intro x
  change (observed B t S x).im < _
  rw [←eq]
  apply numerical (le_refl (-(7/1000))) total len
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right base0 (Real.exp_pos _).le) (sq_nonneg _))
  apply transfer D per (by norm_num) (by norm_num) (by norm_num) hs _ _ cl dl inc _
  · rw [eq]
    exact p.moment_continuous sf sr hr pf pg vel ct t0.ge pos _ _
  · intro a ha
    rw [eq,observed]
    obtain ⟨bd,R,pr,un,ib⟩ := p.bend_and_speed a (pg a) (hr a) (pf a) (slice a) (vel a)
      (by norm_num : (0:ℝ)<400) (bend a ha) (pos a ha.1)
    exact ⟨bd,R,pr,un,by linarith only [ib]⟩
  · intro a ha
    rw [normal a ha.1,eq]
    exact budget a ha

end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.FromLaunch.below
