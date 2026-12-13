import Migration.HeightWeightApplication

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

/-- Only the moment is carried across joins. The pointwise bound is
used once, after the final segment. -/
structure Segment (Y Z : ℝ → ℂ) (d : ℝ) : Prop where
  grow : moment 320000 Z ≤ moment 320000 Y * Real.exp (336000000*d)
  finish : ∀ x, Real.exp (320000*(Z x).im) ≤ (600:ℝ)^2 * moment 320000 Z

theorem FromLaunch.segment (p : FromLaunch γ r f B A)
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
    (budget : ∀ a ∈ Ioo 0 S, mass B (deriv t a) a (t a) ≤ (deriv L a)^2) :
    Segment ((B 0).position (t 0)) ((B S).position (t S)) (L S - L 0) := by
  obtain ⟨D,eq,per,normal⟩ := p.observation sm pos
  have geo (a : ℝ) (ha : a ∈ Ioc 0 S) :
      (∫ x in (0:ℝ)..PhysicalModes.period,
        curvature (D.position a) x ^ 2 * speed (D.position a) x) ≤ 400^2 ∧
      ∃ R : ℝ, 0<R ∧ (∀ x, speed (D.position a) x = R) ∧
        1/(PhysicalModes.period*R)+320000/2 ≤ 600^2 := by
    rw [eq,observed]
    obtain ⟨bd,R,pr,un,ib⟩ := p.bend_and_speed a (pg a) (hr a) (pf a)
      (sf.comp ((contDiff_const (c:=a)).prodMk contDiff_id)) (vel a)
      (by norm_num : (0:ℝ)<400) (bend a ha) (pos a ha.1)
    exact ⟨bd,R,pr,un,by linarith only [ib]⟩
  change Segment (observed B t 0) (observed B t S) _
  rw [←eq]
  constructor
  · rw [show (336000000:ℝ) = 320000*600 + 400*600^2 by norm_num]
    apply moment_growth D per (by norm_num) (by norm_num) (by norm_num) hs _ geo cl dl inc _
    · rw [eq]
      exact p.moment_continuous sf sr hr pf pg vel ct t0 pos _ _
    · intro a ha
      rw [normal a ha.1,eq]
      exact budget a ha
  · obtain ⟨_,R,pr,un,cap⟩ := geo S ⟨hs,le_rfl⟩
    have pd : Function.Periodic (D.position S) PhysicalModes.period := by
      rw [←per]; exact D.periodic _ hs
    exact peak (by norm_num) (D.position_slice_smooth hs) pd pr un cap

theorem Segment.trans {Y Z U V : ℝ → ℂ} {d e : ℝ}
    (p : Segment Y Z d) (q : Segment U V e) (join : moment 320000 U ≤ moment 320000 Z) :
    Segment Y V (d+e) := by
  refine ⟨q.grow.trans ?_, q.finish⟩
  rw [mul_add,Real.exp_add,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (join.trans p.grow) (Real.exp_pos _).le

end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.FromLaunch.segment
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Segment.trans
