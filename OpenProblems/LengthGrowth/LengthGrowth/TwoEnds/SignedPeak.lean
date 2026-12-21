import LengthGrowth.TwoEnds.AttainedPeak

/-! # The entire maximizing core stays in view and the physical maximum converges after scaling -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 420000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows
open Join Quarter Cut Closing
open Real
open LengthGrowth.Inflections
namespace Motion

variable {a : Profile} {R m l w A B C η s t : ℝ} {n : ℤ}
variable {u v : ℝ → ℝ} {d : LowJet}

variable {L : ℝ → ℝ}

variable {x y : Sources}


open Gauge
namespace System
variable (D : System a n R l m η C B)

variable {Z : ℝ → ℝ → ℝ}

theorem Trajectory.peak_error (h : D.Trajectory x Z) (ht : 0 ≤ t) :
    |loopScale t * peak ((D.data x).mkappa Z t) - peak a.k| ≤ exp (-η*loopClock t)/100 := by
  let r := loopClock t
  have p : 0 ≤ r := (loopClock_pos ht).le
  have v (u) (hu : u ∈ Icc (0:ℝ) 1) :
      abs (|((D.data x).V r u)| - |a.k (D.point x r u)|) ≤ exp (-η*r)/100 :=
    (abs_abs_sub_abs_le_abs_sub _ _).trans
      (h.toEvolution.accuracy D h.accurate p hu).1
  obtain ⟨s,hs,k,g⟩ := (Integrals.peak_data D.right.front).2
  obtain ⟨z,hz,q,w⟩ := (h.material.peak_arc _ t).2
  obtain ⟨a₁,a₂⟩ := h.toEvolution.reach D h.accurate r
  have i := h.toEvolution.index_mem D (s := s) (t := r)
    ⟨by linarith [hs.1],by linarith [hs.2]⟩
  have b := v _ i
  rw [h.toEvolution.index_eq D] at b
  rw [q,← k]
  exact abs_le.mpr ⟨(abs_le.mp b).1.trans (sub_le_sub_right (w _ i) _),
    (sub_le_sub_left (g (D.point x r z)) _).trans (abs_le.mp (v z hz)).2⟩

theorem Trajectory.maximum (h : D.Trajectory x Z) :
    Tendsto (fun t => dilation t * peak (afterOne ((D.data x).mkappa Z) t))
      atTop (𝓝 (peak a.k)) := by
  have r : Tendsto (fun t : ℝ => loopClock (t+1)) atTop atTop :=
    loopClock_top.comp (tendsto_atTop_add_const_right _ (1:ℝ) tendsto_id)
  have g : Tendsto (fun t => loopScale (t+1) * peak ((D.data x).mkappa Z (t+1)))
      atTop (𝓝 (peak a.k)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [((D.error_limit).comp r).eventually (gt_mem_nhds hε),
      eventually_ge_atTop (0:ℝ)] with t v ht
    rw [Real.dist_eq]
    exact (h.peak_error D (add_nonneg ht zero_le_one)).trans_lt v
  have v := (scale_ratio zero_le_one).mul g
  rw [one_mul] at v
  apply v.congr
  intro t
  rw [← mul_assoc,div_mul_cancel₀ _ (loopScale_pos _).ne']
  rfl

end System
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.System.Trajectory.peak_error
#print axioms LengthGrowth.TwoEnds.Motion.System.Trajectory.maximum
