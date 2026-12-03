import LengthGrowth.ActualFlow.PhysicalIndexCell
import LengthGrowth.ActualFlow.ThresholdPartition
import Mathlib.Algebra.BigOperators.Fin

noncomputable section
open Set MeasureTheory
namespace LengthGrowth.ActualFlow.RectangularSpectrum

theorem closed_curve_partition (c : ClosedFrenetCurve) :
    ∃cells,ThresholdPartition (cellCost c) (1/4096) c.period 0 cells := by
  let X:=∫s in 0..c.period,c.curvature s^2
  let Y:=∫s in 0..c.period,c.force s^2
  let η:=min 1 ((1/4096)/(1+X+Y))
  have X0 : 0≤X:=intervalIntegral.integral_nonneg_of_forall c.period_pos.le (fun s=>sq_nonneg _)
  have Y0 : 0≤Y:=intervalIntegral.integral_nonneg_of_forall c.period_pos.le (fun s=>sq_nonneg _)
  have ep : 0<η := lt_min (by norm_num) (by positivity)
  apply threshold_partition_exists c.period_pos.le ep
  · intro a _
    have cx:=intervalIntegral.continuous_primitive (c.curvature_continuous.pow 2).intervalIntegrable a (μ:=volume)
    have cy:=intervalIntegral.continuous_primitive (c.force_continuous.pow 2).intervalIntegrable a (μ:=volume)
    exact (((continuous_id.sub continuous_const).mul cx).add (((continuous_id.sub continuous_const).pow 5).mul cy)).continuousOn
  · intro a _
    norm_num [cellCost]
  · intro a ha b hb hit
    by_contra bad
    have small:=lt_of_not_ge bad
    have h1:=small.trans_le (min_le_left _ _)
    have h2:=small.trans_le (min_le_right _ _)
    have z:=sub_nonneg.mpr hb.1
    have hp5 : (b-a)^5≤b-a :=
      (pow_le_pow_of_le_one z h1.le (show 1≤5 by decide)).trans_eq (pow_one _)
    have x:=intervalIntegral.integral_mono_interval (μ:=volume) ha.1 hb.1 hb.2
      (Filter.Eventually.of_forall (fun s=>sq_nonneg (c.curvature s))) ((c.curvature_continuous.pow 2).intervalIntegrable _ _)
    have y:=intervalIntegral.integral_mono_interval (μ:=volume) ha.1 hb.1 hb.2
      (Filter.Eventually.of_forall (fun s=>sq_nonneg (c.force s))) ((c.force_continuous.pow 2).intervalIntegrable _ _)
    change _ ≤X at x
    change _ ≤Y at y
    have upper : cellCost c a b≤(b-a)*(X+Y) := by
      dsimp only [cellCost]
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_left x z)
        ((mul_le_mul_of_nonneg_left y (pow_nonneg z 5)).trans (mul_le_mul_of_nonneg_right hp5 Y0))
    have h:= (lt_div_iff₀ (show 0<1+X+Y by positivity)).mp h2
    rw [hit] at upper
    linarith

theorem partition_bound_integral_nonneg (c : ClosedFrenetCurve) {a L : ℝ}
    {cells : List (ℝ × ℝ)} (P : ThresholdPartition (cellCost c) (1/4096) L a cells)
    {v j q : ℝ → ℝ} (dv : ∀t,HasDerivAt v (j t) t) (dj : ∀t,HasDerivAt j (q t) t)
    (cq : Continuous q) (clamp : ∀p∈cells,v p.1=0 ∧ j p.1=0) :
    0≤∫t in a..L, (q t)^2/2-7/2*(c.curvature t)^4*(v t)^2 := by
  have cv : Continuous v:=continuous_iff_continuousAt.mpr (fun t=>(dv t).continuousAt)
  have cc:=c.curvature_continuous
  have ci : Continuous (fun t=>(q t)^2/2-7/2*(c.curvature t)^4*(v t)^2) := by fun_prop
  induction P with
  | last le small =>
    obtain ⟨x,y⟩:=clamp _ (List.mem_cons_self ..)
    exact physical_clamped_cell c le small dv dj cq x y
  | @step a b tail lt eq rest ih =>
    obtain ⟨x,y⟩:=clamp _ (List.mem_cons_self ..)
    have one:=physical_clamped_cell c lt.le eq.le dv dj cq x y
    have later:=ih (fun p hp=>clamp p (List.mem_cons_of_mem _ hp))
    rw [←intervalIntegral.integral_add_adjacent_intervals (b:=b)
      (ci.intervalIntegrable _ _) (ci.intervalIntegrable _ _)]
    exact add_nonneg one later

/-- The complete-period physical Hessian is nonnegative on the simultaneous
kernel of all pairs of endpoint evaluations. -/
theorem partition_graph_hessian_nonneg (c : ClosedFrenetCurve)
    {cells : List (ℝ × ℝ)} (P : ThresholdPartition (cellCost c) (1/4096) c.period 0 cells)
    {v j q : ℝ → ℝ} (dv : ∀t,HasDerivAt v (j t) t) (dj : ∀t,HasDerivAt j (q t) t)
    (cq : Continuous q) (pv : Function.Periodic v c.period) (pj : Function.Periodic j c.period)
    (clamp : ∀p∈cells,v p.1=0 ∧ j p.1=0) :
    0≤∫t in 0..c.period,graphHessianAt c v t :=
  (partition_bound_integral_nonneg c P dv dj cq clamp).trans (graph_hessian_fourier_bound c dv dj cq pv pj)

end LengthGrowth.ActualFlow.RectangularSpectrum
#print axioms LengthGrowth.ActualFlow.RectangularSpectrum.closed_curve_partition
#print axioms LengthGrowth.ActualFlow.RectangularSpectrum.partition_graph_hessian_nonneg
