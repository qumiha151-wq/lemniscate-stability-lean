import Migration.VariationSlope
import Migration.VariationMaximum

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

/-- Upper support comparison with an arbitrary observation schedule.
No normal reparametrization, differentiable maximizer, or estimate of the
tangential motion is required. -/
theorem compare_height (p : Evolution γ r f B A)
    (joint : ContinuousOn (positionFamily (fun s => (B s).position)) (region (Ici 0)))
    {a b : ℝ} {t C : ℝ → ℝ}
    (ab : a ≤ b) (ct : ContinuousOn t (Icc a b)) (tn : 0 ≤ t a)
    (ht : ∀ s ∈ Ioc a b, 0 < t s) (dt : ∀ s ∈ Ioc a b, DifferentiableAt ℝ t s)
    (cc : ContinuousOn C (Icc a b)) (dc : ∀ s ∈ Ioc a b, DifferentiableAt ℝ C s)
    (start : ∀ x, ((B a).position (t a) x).im ≤ C a)
    (rate : ∀ s ∈ Ioc a b, ∀ x,
      (∀ y, ((B s).position (t s) y).im ≤ ((B s).position (t s) x).im) →
      normalChange B t s x * (normal ((B s).position (t s)) x).im ≤ deriv C s) :
    ∀ x, ((B b).position (t b) x).im ≤ C b := by
  let g := fun s x => ((B s).position (t s) x).im - C s
  have nonneg (s : ℝ) (hs : s ∈ Icc a b) : 0 ≤ t s := by
    rcases hs.1.eq_or_lt with e|l
    · rwa [←e]
    · exact (ht s ⟨l,hs.2⟩).le
  have cont : ContinuousOn (Function.uncurry g) (Icc a b ×ˢ Icc 0 PhysicalModes.period) := by
    have mp : MapsTo Prod.fst (Icc a b ×ˢ Icc 0 PhysicalModes.period) (Icc a b) :=
      fun _ hz => hz.1
    have inp := continuousOn_fst.prodMk ((ct.comp continuousOn_fst mp).prodMk continuousOn_snd)
    exact (Complex.continuous_im.comp_continuousOn (joint.comp inp (fun z hz => ⟨mem_univ _,nonneg z.1 hz.1,mem_univ _⟩))).sub
      (cc.comp continuousOn_fst mp)
  have per (s : ℝ) (hs : s ∈ Icc a b) : Function.Periodic (g s) PhysicalModes.period := by
    have h := (((p.orbits s).motion (t s+1) (by linarith [nonneg s hs])).2.2.2.1
      (t s) ⟨nonneg s hs,(lt_add_one _).le⟩).1
    intro x
    simp only [g,h x]
  intro x
  apply sub_nonpos.mp
  refine height_barrier ab period_pos cont per (fun y => sub_nonpos.mpr (start y)) ?_ x
  intro s hs u top
  have mx : ∀ y, ((B s).position (t s) y).im ≤ ((B s).position (t s) u).im :=
    fun y => (sub_le_sub_iff_right (C s)).mp (top y)
  have slope := (p.top_rate (ht s hs) (dt s hs) mx).sub (dc s hs).hasDerivAt
  exact ⟨slope.differentiableAt,slope.deriv.trans_le (sub_nonpos.mpr (rate s hs u mx))⟩

end Evolution

end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Evolution.compare_height
