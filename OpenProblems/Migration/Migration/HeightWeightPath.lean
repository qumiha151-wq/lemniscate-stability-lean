import Migration.HeightWeightMetric
import Migration.ResponseTrace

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

def observed (B : Members) (t : ℝ → ℝ) (s : ℝ) := (B s).position (t s)

theorem observation (p : Evolution γ r f B A) {t : ℝ → ℝ}
    (sm : ContDiffOn ℝ ∞ t (Ioi 0)) (pos : ∀ s, 0 < s → 0 < t s) :
    ∃ D : SmoothPeriodicImmersion (Ioi 0), D.position = observed B t ∧
      D.period = PhysicalModes.period ∧
      ∀ s, 0 < s → D.frameNormal s = response B (deriv t s) s (t s) := by
  have smooth : ContDiffOn ℝ ∞ (Function.uncurry (observed B t)) ((Ioi 0 : Set ℝ) ×ˢ univ) := by
    have ct := sm.comp (contDiffOn_fst (s:=(Ioi 0 : Set ℝ) ×ˢ (univ : Set ℝ)))
      (fun _ hz => hz.1)
    exact p.smooth.comp (contDiffOn_fst.prodMk (ct.prodMk contDiffOn_snd))
      (fun z hz => ⟨mem_univ _,pos _ hz.1,hz.2⟩)
  let D : SmoothPeriodicImmersion (Ioi 0) :=
    ⟨isOpen_Ioi, PhysicalModes.period, period_pos, observed B t, smooth,
      fun s hs => p.periodic s _ (pos s hs), fun s hs => (B s).immersion _ (pos s hs)⟩
  refine ⟨D,rfl,rfl,?_⟩
  intro s hs
  funext x
  have dt := (sm.differentiableOn (by simp) s hs).differentiableAt (isOpen_Ioi.mem_nhds hs)
  have eq := p.change_clock (Y:=observed B t) (Eventually.of_forall (fun _ => rfl))
    dt (Or.inl (pos s hs)) (deriv t s) x
  rw [sub_self,zero_mul,add_zero] at eq
  exact eq.symm

end Evolution

end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Evolution.observation
