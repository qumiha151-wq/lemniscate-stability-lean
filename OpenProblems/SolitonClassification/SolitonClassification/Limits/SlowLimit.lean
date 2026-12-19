import SolitonClassification.Limits.TangentFrame
import SolitonClassification.Limits.AveragedLaw

/-! # A high-stress limit and its local clock rate -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 85000

namespace ClosedSimilarity.Limits

/-- Limits are locally uniform in arclength on every compact interval. -/
structure Convergence (z : ℕ → Motion) (Y W : ℝ → ℂ) : Prop where
  fast : Tendsto (fun n => (z n).h) atTop atTop
  gen : Tendsto (fun n => (z n).D) atTop (𝓝 1)
  pos : ∀ x, Tendsto (fun p => (z p.1).Y p.2) (focus x) (𝓝 (Y x))
  stress : ∀ x, Tendsto (fun p => (z p.1).W p.2) (focus x) (𝓝 (W x))

theorem at_focus (x : ℝ) : Tendsto (fun n : ℕ => (n,x)) atTop (focus x) :=
  tendsto_id.prodMk tendsto_const_nhds

def axis (W : ℝ → ℂ) (t : ℝ) := W t/(‖W t‖:ℂ)

namespace Convergence
variable {z : ℕ → Motion} {Y W : ℝ → ℂ} {x : ℝ} (a : Convergence z Y W)
include a


theorem point (t : ℝ) : Tendsto (fun n => (z n).Y t) atTop (𝓝 (Y t)) :=
  (a.pos t).comp (at_focus t)

theorem value (t : ℝ) : Tendsto (fun n => (z n).W t) atTop (𝓝 (W t)) :=
  by simpa only [Function.comp_def] using (a.stress t).comp (at_focus t)

theorem norm (x : ℝ) :
    Tendsto (fun p => (z p.1).w p.2) (focus x) (𝓝 ‖W x‖) := (a.stress x).norm

theorem pos_norm (h : 0<‖W x‖) :
    ∀ᶠ p in focus x, 0<(z p.1).w p.2 := (a.norm x).eventually (lt_mem_nhds h)

theorem direction (h : 0<‖W x‖) :
    Tendsto (fun p => (z p.1).e p.2) (focus x) (𝓝 (axis W x)) :=
  (a.stress x).div (a.norm x).ofReal (Complex.ofReal_ne_zero.mpr h.ne')

theorem rate (h : 0<‖W x‖) :
    Tendsto (fun p => (z p.1).clock p.2/(z p.1).h) (focus x) (𝓝 (√(2*‖W x‖)/2)) := by
  have u : Tendsto (fun p => (z p.1).D) (focus x) (𝓝 1) := a.gen.comp tendsto_fst
  have l := (((u.norm.mul (a.pos x).norm).div ((a.norm x).const_mul 2)
    (by positivity)).div_atTop (a.fast.comp (tendsto_fst (g:=𝓝 x))))
  have g : Tendsto (fun p => (z p.1).r p.2/2) (focus x) (𝓝 (√(2*‖W x‖)/2)) :=
    ((a.norm x).const_mul 2).sqrt.div_const 2
  rw [tendsto_iff_dist_tendsto_zero]
  have v := tendsto_iff_dist_tendsto_zero.mp g
  have d := l.add v
  rw [zero_add] at d
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ d
  filter_upwards [a.pos_norm h] with p hp
  refine (dist_triangle _ ((z p.1).r p.2/2) _).trans (add_le_add_left ?_ _)
  rw [Real.dist_eq]
  exact (z p.1).clock_error hp
end Convergence

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Convergence.rate
