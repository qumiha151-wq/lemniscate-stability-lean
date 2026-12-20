import LengthGrowth.Inflections.PeakQuarter

/-! # Sharp maximum comparison and the limiting rescaled curvature -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Inflections
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront

open LengthGrowth.RotatingFront.Rows
open LengthGrowth.RotatingFront.Rows.Join
open LengthGrowth.Winding

variable {a : Profile} {C R B η : ℝ} {l : ℝ → ℝ}
variable {W : LoopData} {Q : ℝ → ℝ → ℝ}

variable {Z : ℝ → ℝ → ℝ}
variable (e : Evolution a C R B η l W Q) (h : Labels Z)
variable {b : ℝ}


include e h

theorem peak_error {t : ℝ} (ht : 0 ≤ t) (i : 112 ≤ l (loopClock t)) :
    |loopScale t * peak (relabel (physK W) Z t) - peak a.k| ≤ B * Real.exp (-η*loopClock t) := by
  let u := loopClock t
  have v (x) (hx : x ∈ Icc (0:ℝ) 1) :
      abs (|W u 0 x| - |a.k (l u * x)|) ≤ B * Real.exp (-η*u) :=
    (abs_abs_sub_abs_le_abs_sub _ _).trans (e.bound _ (loopClock_pos ht).le x hx)
  obtain ⟨s,hs,r,m⟩ := (profile_peak e).2
  obtain ⟨z,hz,p,w⟩ := peak_repr e h ht
  have d : 0 < l u := zero_lt_one.trans_le (e.flow.lower u)
  have j : s/l u ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg hs.1 d.le,(div_le_one d).mpr (hs.2.trans i)⟩
  have a₁ := v _ j
  rw [mul_div_cancel₀ _ d.ne'] at a₁
  rw [p,← r]
  exact abs_le.mpr ⟨(abs_le.mp a₁).1.trans (sub_le_sub_right (w _ j) _),
    (sub_le_sub_left (m (l u*z)) _).trans (abs_le.mp (v z hz)).2⟩

theorem peak_limit (hb : 0 ≤ b) :
    Tendsto (fun t => dilation t * peak (restart b (relabel (physK W) Z) t))
      atTop (𝓝 (peak a.k)) := by
  have r : Tendsto (fun t => loopClock (t+b)) atTop atTop :=
    loopClock_top.comp (tendsto_atTop_add_const_right _ b tendsto_id)
  have g : Tendsto (fun t => loopScale (t+b) * peak (relabel (physK W) Z (t+b)))
      atTop (𝓝 (peak a.k)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [((error_vanishes e).comp r).eventually (gt_mem_nhds hε),
      (e.limits.1.comp r).eventually (eventually_ge_atTop 112),
      eventually_ge_atTop (0:ℝ)] with t v i ht
    rw [Real.dist_eq]
    exact (peak_error e h (add_nonneg ht hb) i).trans_lt v
  have v := (scale_ratio hb).mul g
  rw [one_mul] at v
  apply v.congr
  intro t
  rw [← mul_assoc,div_mul_cancel₀ _ (loopScale_pos _).ne']
  rfl

end LengthGrowth.Inflections

#print axioms LengthGrowth.Inflections.peak_error
#print axioms LengthGrowth.Inflections.peak_limit
