import SolitonClassification.Paired.Supports

/-! # The angle range from closure and bending -/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
open Real
open ClosedSimilarity.Endpoint
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Paired

namespace Circuit
variable {α b L l r s : ℝ} {z : PeriodicSupportProfile α b L} (h : Circuit z l r)
include h

theorem opposite : (∫ s in r..(l+L),z.k s) = -angle z l r := by
  have i := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    (z.continuous_k.intervalIntegrable l r) (z.continuous_k.intervalIntegrable r (l+L))
  exact eq_neg_of_add_eq_zero_right (i.trans h.finish)

theorem short : angle z l r/2 < π := by
  let A := ∫ s in l..r,z.k s^2
  let B := ∫ s in r..(l+L),z.k s^2
  have a : 0 ≤ A := intervalIntegral.integral_nonneg h.lr.le fun _ _ => sq_nonneg _
  have b : 0 ≤ B := intervalIntegral.integral_nonneg h.rl.le fun _ _ => sq_nonneg _
  have i := LowBending.interval_integral_mul_sq_le (continuous_const (y:=(1:ℝ))) z.continuous_k h.lr.le
  have j := LowBending.interval_integral_mul_sq_le (continuous_const (y:=(1:ℝ))) z.continuous_k h.rl.le
  simp only [one_mul,one_pow,intervalIntegral.integral_const,smul_eq_mul,mul_one,
    h.opposite,neg_sq] at i j
  have t : (angle z l r)^2 ≤ (r-l)*A := i
  have g : (angle z l r)^2 ≤ (l+L-r)*B := j
  have v := join_Cauchy t g (sub_nonneg.mpr h.lr.le) a (sub_nonneg.mpr h.rl.le) b
  have e : A+B=(∫ s in (0:ℝ)..L,z.k s^2) := split_energy z l r
  rw [e,show r-l+(l+L-r)=L by ring] at v
  nlinarith only [v,h.cap,h.turn_pos,pi_gt_three]

end Circuit

end ClosedSimilarity.Paired

namespace ClosedSimilarity.Paired

namespace Circuit
variable {α b L l r s : ℝ} {z : PeriodicSupportProfile α b L} (h : Circuit z l r)
include h

theorem split_cos (t : ℝ) :
    (∫ s in l..r,cos (angle z l s-t))+(∫ s in r..(l+L),cos (angle z l s-t))=0 := by
  have j : Continuous (fun s => cos (angle z l s-t)) :=
    continuous_cos.comp ((cangle z l).sub continuous_const)
  rw [intervalIntegral.integral_add_adjacent_intervals
    (j.intervalIntegrable _ _) (j.intervalIntegrable _ _)]
  exact h.cos_close t

theorem long : π/2 < angle z l r/2 := by
  by_contra! hc
  let t := angle z l r/2
  have j : Continuous (fun s => cos (angle z l s-t)) :=
    continuous_cos.comp ((cangle z l).sub continuous_const)
  have i (s : ℝ) (hs : angle z l s ∈ Ioo 0 (angle z l r)) :
      0 < cos (angle z l s-t) := by
    unfold t
    apply cos_pos_of_mem_Ioo
    constructor <;> linarith [hs.1,hs.2]
  have e := positive_inside h.lr j (fun s hs => i s (h.first_inside hs))
  have v := positive_inside h.rl j (fun s hs => i s (h.second_inside hs))
  linarith only [h.split_cos t,e,v]

theorem interval (hs : s ∈ Icc l (l+L)) : angle z l s ∈ Icc 0 (angle z l r) := by
  rcases le_total s r with u|u
  · have i : s ∈ Icc l r := ⟨hs.1,u⟩
    rw [←start z l]
    exact ⟨h.climbing.monotoneOn (left_mem_Icc.mpr h.lr.le) i hs.1,
      h.climbing.monotoneOn i (right_mem_Icc.mpr h.lr.le) u⟩
  have i : s ∈ Icc r (l+L) := ⟨u,hs.2⟩
  rw [←h.finish]
  exact ⟨h.descending.antitoneOn i (right_mem_Icc.mpr h.rl.le) hs.2,
    h.descending.antitoneOn (left_mem_Icc.mpr h.rl.le) i u⟩

end Circuit

end ClosedSimilarity.Paired

namespace ClosedSimilarity.Paired

namespace Circuit
variable {α b L l r s : ℝ} {z : PeriodicSupportProfile α b L} (h : Circuit z l r)
include h

omit h in
theorem cs_angle (z : PeriodicSupportProfile α b L) (l : ℝ)
    {f : ℝ → ℝ} (c : Continuous f) {x y : ℝ} (w : x < y) :
    (∫ u in (angle z l x)..(angle z l y),f u)^2 ≤
      (∫ s in x..y,f (angle z l s)^2)*(∫ s in x..y,z.k s^2) := by
  have j := intervalIntegral.integral_comp_mul_deriv (a:=x) (b:=y)
    (fun s _ => dangle z l s) z.continuous_k.continuousOn c
  rw [←j]
  exact LowBending.interval_integral_mul_sq_le (c.comp (cangle z l)) z.continuous_k w.le

/-- A comparison with any angular weight.  In particular the arclengths
of the two pieces need not agree. -/
theorem action_bound {f : ℝ → ℝ} (c : Continuous f) :
    (2*(∫ u in (0:ℝ)..(angle z l r),f u))^2 ≤
      (∫ s in l..(l+L),f (angle z l s)^2)*(∫ s in (0:ℝ)..L,z.k s^2) := by
  have i := cs_angle z l c h.lr
  have j := cs_angle z l c h.rl
  rw [start] at i
  rw [h.finish,intervalIntegral.integral_symm,neg_sq] at j
  have k {x y : ℝ} (e : x < y) (F : ℝ → ℝ) : 0 ≤ ∫ s in x..y,F s^2 :=
    intervalIntegral.integral_nonneg e.le (fun _ _ => sq_nonneg _)
  have q := join_Cauchy i j (k h.lr _) (k h.lr _) (k h.rl _) (k h.rl _)
  have g : Continuous (fun s => f (angle z l s)^2) := (c.comp (cangle z l)).pow 2
  rw [intervalIntegral.integral_add_adjacent_intervals (g.intervalIntegrable _ _)
    (g.intervalIntegrable _ _),split_energy z l r,←two_mul] at q
  exact q

end Circuit

end ClosedSimilarity.Paired

namespace ClosedSimilarity.Paired

def actionWeight (t x : ℝ) := √(cos (x-t)-cos t)

theorem weight_cont (t : ℝ) : Continuous (actionWeight t) := by unfold actionWeight;fun_prop

theorem weight_symm (t : ℝ) :
    (∫ u in (0:ℝ)..(2*t),actionWeight t u)=2*LowBending.ClosedFrenetCurve.zeroTurnAction t := by
  let w (u : ℝ) := √(cos u-cos t)
  have g : Continuous w := (continuous_cos.sub continuous_const).sqrt
  have e := intervalIntegral.integral_comp_sub_right (a:=(0:ℝ)) (b:=2*t) w t
  rw [zero_sub,show 2*t-t=t by ring] at e
  have i := intervalIntegral.integral_comp_neg (a:=(0:ℝ)) (b:=t) w
  have d : (∫ u in (-t)..0,w u)=LowBending.ClosedFrenetCurve.zeroTurnAction t := by
    simpa only [w,neg_zero,cos_neg,LowBending.ClosedFrenetCurve.zeroTurnAction] using i.symm
  have j := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    (g.intervalIntegrable (-t) 0) (g.intervalIntegrable 0 t)
  rw [←j,d] at e
  rw [two_mul (LowBending.ClosedFrenetCurve.zeroTurnAction t)]
  exact e

end ClosedSimilarity.Paired

namespace ClosedSimilarity.Paired

namespace Circuit
variable {α b L l r s : ℝ} {z : PeriodicSupportProfile α b L} (h : Circuit z l r)
include h

theorem weight_cost {t : ℝ} (e : angle z l r=2*t) :
    (∫ s in l..(l+L),actionWeight t (angle z l s)^2)=L*(-cos t) := by
  have d : t < π := by linarith [h.short]
  have j : (∫ s in l..(l+L),actionWeight t (angle z l s)^2)=
      ∫ s in l..(l+L),cos (angle z l s-t)-cos t := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le (h.lr.trans h.rl).le] at hs
    have u := h.interval hs
    change actionWeight t (angle z l s)^2=_
    unfold actionWeight
    apply Real.sq_sqrt
    rw [←cos_abs (angle z l s-t)]
    apply sub_nonneg.mpr
    apply cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) d.le
    rw [abs_le]
    constructor <;> linarith [u.1,u.2]
  have v : Continuous (fun s => cos (angle z l s-t)) :=
    continuous_cos.comp ((cangle z l).sub continuous_const)
  rw [j,intervalIntegral.integral_sub (v.intervalIntegrable _ _) intervalIntegrable_const,
    h.cos_close,intervalIntegral.integral_const,smul_eq_mul]
  ring

end Circuit

end ClosedSimilarity.Paired

namespace ClosedSimilarity.Paired

namespace Circuit
variable {α b L l r s : ℝ} {z : PeriodicSupportProfile α b L} (h : Circuit z l r)
include h

theorem turn_limits : 4.32 < angle z l r ∧ angle z l r < 4.85 := by
  let t := angle z l r/2
  have e : angle z l r=2*t := by unfold t;ring
  have g := h.action_bound (weight_cont t)
  rw [h.weight_cost e,e,weight_symm] at g
  have c : 0 ≤ -cos t := by
    have i : cos t ≤ cos (π/2) := cos_le_cos_of_nonneg_of_le_pi (by positivity)
      h.short.le h.long.le
    rw [cos_pi_div_two] at i
    exact neg_nonneg.mpr i
  rw [e]
  apply TurnBand.angle_band h.long h.short
  linarith only [g,mul_le_mul_of_nonneg_right h.cap c]

theorem band : Band (3-4*(angle z l r/π)^2/3) (angle z l r/π) := by
  have j := TurnBand.frequency_band h.turn_limits.1 h.turn_limits.2
  exact (window_of_band h.turn_pos j.2.1 j.2.2.2.1).band h.turn_pos

end Circuit

end ClosedSimilarity.Paired

#print axioms ClosedSimilarity.Paired.Circuit.opposite
#print axioms ClosedSimilarity.Paired.Circuit.short
#print axioms ClosedSimilarity.Paired.Circuit.split_cos
#print axioms ClosedSimilarity.Paired.Circuit.long
#print axioms ClosedSimilarity.Paired.Circuit.interval
#print axioms ClosedSimilarity.Paired.Circuit.cs_angle
#print axioms ClosedSimilarity.Paired.Circuit.action_bound
#print axioms ClosedSimilarity.Paired.weight_cont
#print axioms ClosedSimilarity.Paired.weight_symm
#print axioms ClosedSimilarity.Paired.Circuit.weight_cost
#print axioms ClosedSimilarity.Paired.Circuit.turn_limits
#print axioms ClosedSimilarity.Paired.Circuit.band
