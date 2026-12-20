import SolitonClassification.Reflection.ActualDrawing

/-! # Uniform convergence on compact intervals of physical scaled arclength -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Reflection
open SlowStress

namespace Timing
open Axes Oval

variable {a : ℝ} {P : ℕ → Journey} {M N : ℕ → ℕ} {X : ℕ → Profile} (s : Laps a P M N X)
include s

theorem via_time :
    TendstoLocallyUniformly (fun j t => track (X j) (time a t)) (Oval.trace a) atTop := by
  apply Metric.tendstoLocallyUniformly_iff.mpr
  intro ε i x
  refine ⟨Icc (x-1) (x+1),Icc_mem_nhds (by linarith) (by linarith),?_⟩
  have h := _root_.half_pos i
  filter_upwards [bounded s (B:=|x|+1) h,clock_local s (B:=|x|+1) h]
    with j u v t b
  have w : |t|≤|x|+1 :=
    abs_le.mpr ⟨by linarith [b.1,neg_le_abs x],by linarith [b.2,le_abs_self x]⟩
  have y := (resample (X j) (P j) a t).trans_lt (v t w)
  apply (dist_triangle _ (scene (P j) (X j) t) _).trans_lt
  linarith only [y,u t w]

theorem local_arclength :
    TendstoLocallyUniformly (fun j => track (X j)) (path a) atTop := by
  have c : Continuous (phaseAt a) :=
    continuous_iff_continuousAt.mpr fun x => (phase_d s.ratio x).continuousAt
  have k := (via_time s).comp _ c
  simp only [Function.comp_def,time_phase s.ratio] at k
  exact k

omit s in
theorem derivative_gap {a : ℝ} (i : a∈Ioo (0:ℝ) 1) (q : Profile) (τ σ : ℝ) :
    0<1-γ ∧ 1-γ≤dist (deriv (track q) τ) (deriv (path a) σ) := by
  have h := norm_sub_norm_le (deriv (track q) τ) (deriv (path a) σ)
  rw [unit,(path_speed i _).1,←dist_eq_norm] at h
  exact ⟨sub_pos.mpr gamma_lt_one,h⟩

end Timing

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Timing.local_arclength
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Timing.derivative_gap
