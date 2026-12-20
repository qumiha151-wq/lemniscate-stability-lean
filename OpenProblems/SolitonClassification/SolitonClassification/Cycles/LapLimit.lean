import SolitonClassification.Cycles.AlignEllipse

/-! # Rescale to one geometric lap and align at the stress maximum -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Cycles
open Reflection SlowStress Mirror
def totalLength (t : ℝ) (N : ℕ) := N/omega0 * ovalMoment t 1

def fullLap (p : Profile) (σ t : ℝ) := aligned p σ (p.length*t)

def standardLap (a : ℝ) (N : ℕ) (t : ℝ) := outline a (totalLength a N*t)

theorem lap_periodic (p : Profile) (σ : ℝ) : Function.Periodic (fullLap p σ) 1 := by
  intro x
  unfold fullLap aligned
  rw [mul_add,mul_one,p.closed]

variable {p : ℕ → Profile} {Y W : ℝ → ℂ} {L σ : ℝ} {N : ℕ}
    (a : Convergence (fun n => (p n).slow) Y W)
    (e : Ellipse Y W) (l : Tendsto (fun n => (p n).length) atTop (𝓝 L))
    (h : Ellipse.Signed Y W σ) (m : EllipseMoments Y W L N)

include a e l h m in
theorem moving_lap (x : ℝ) :
    Tendsto (fun r : ℕ × ℝ => fullLap (p r.1) σ r.2)
      (focus x) (𝓝 (standardLap (ratio Y) N x)) := by
  have j : Tendsto (@Prod.fst ℕ ℝ) (focus x) atTop := tendsto_fst
  have k : Tendsto (@Prod.snd ℕ ℝ) (focus x) (𝓝 x) := tendsto_snd
  have y := (a.pos (L*x)).comp (j.prodMk ((l.comp j).mul k))
  have w := (((a.direction (e.live 0)).comp (at_focus 0)).comp j).star
  rw [standardLap,totalLength,←m.length,limit_formula (Profile.trace a) e h]
  exact ((orient_c σ).tendsto _).comp (y.mul w)

include a e l h m in
theorem compact_lap :
    TendstoLocallyUniformly (fun n => fullLap (p n) σ) (standardLap (ratio Y) N) atTop := by
  rw [tendstoLocallyUniformly_iff_forall_tendsto]
  intro x
  have c : Continuous (standardLap (ratio Y) N) := by
    unfold standardLap
    simp_rw [limit_formula (Profile.trace a) e h]
    exact (orient_c _).comp (((Profile.trace a).yc.comp
      (continuous_const.mul continuous_id')).mul continuous_const)
  exact ((((c.tendsto x).comp tendsto_snd).prodMk_nhds
    (moving_lap a e l h m x)).mono_right (nhds_le_uniformity _))
end Cycles

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.moving_lap
#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.compact_lap
