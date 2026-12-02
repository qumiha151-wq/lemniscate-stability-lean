import SolitonClassification.LowBendingArclength

noncomputable section
open Set MeasureTheory
set_option backward.isDefEq.respectTransparency false
namespace ClosedSimilarity.CurvatureStrip

private theorem two_arcs_ordered {L x y:ℝ} {f g:ℝ→ℂ} (per:f L=f 0)
    (der:∀s,HasDerivAt f (g s) s) (cg:Continuous g) (x0:0≤x) (xy:x≤y) (yl:y≤L) :
    2*‖f y-f x‖≤∫s in 0..L,‖g s‖ := by
  have arc (a b:ℝ) (ab:a≤b) : ‖f b-f a‖≤∫s in a..b,‖g s‖ := by
    rw [←intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _=>der s) (cg.intervalIntegrable a b)]
    exact intervalIntegral.norm_integral_le_integral_norm ab
  have r := norm_add_le (f L-f y) (f x-f 0)
  rw [show f L-f y+(f x-f 0)=f x-f y by rw [per]; abel,norm_sub_rev (f x) (f y)] at r
  have e := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    (cg.norm.intervalIntegrable 0 x) (cg.norm.intervalIntegrable x y)
  have e' := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    (cg.norm.intervalIntegrable 0 y) (cg.norm.intervalIntegrable y L)
  linarith only [arc x y xy,arc 0 x x0,arc y L yl,r,e,e']

/-- Both arcs from x to y bound the same oscillation on a periodic trace. -/
theorem period_oscillation_square {L x y:ℝ} {f g:ℝ→ℂ} (lp:0<L) (per:f L=f 0)
    (der:∀s,HasDerivAt f (g s) s) (cg:Continuous g) (hx:x∈Icc 0 L) (hy:y∈Icc 0 L) :
    4*‖f y-f x‖^2 ≤ L*(∫s in 0..L,‖g s‖^2) := by
  have lo : 2*‖f y-f x‖≤∫s in 0..L,‖g s‖ := by
    rcases le_total x y with h|h
    · exact two_arcs_ordered per der cg hx.1 h hy.2
    · rw [norm_sub_rev (f y) (f x)]
      exact two_arcs_ordered per der cg hy.1 h hx.2
  have cs := LowBending.interval_integral_mul_sq_le (f:=fun _:ℝ=>(1:ℝ)) continuous_const cg.norm lp.le
  simp only [one_mul,one_pow,intervalIntegral.integral_const,smul_eq_mul,sub_zero,mul_one] at cs
  have sq := pow_le_pow_left₀ (mul_nonneg (by norm_num) (norm_nonneg _)) lo 2
  linarith only [sq,cs]

/-- Sharp periodic Wirtinger iterated over the first four zero-mean derivatives,
using 3 as a rational lower bound for π. -/
theorem fifth_periodic_oscillation {L B x y:ℝ} (lp:0<L)
    (h:ℕ→ℝ→ℂ) (d:∀ n s,HasDerivAt (h n) (h (n+1) s) s)
    (per:∀ n,h n L=h n 0) (top:∀s∈Icc 0 L,‖h 5 s‖≤B)
    (hx:x∈Icc 0 L) (hy:y∈Icc 0 L) :
    4*‖h 0 y-h 0 x‖^2 ≤ L^2*(L^2/36)^4*B^2 := by
  let W := fun n:ℕ=>∫s in 0..L,‖h n s‖^2
  have cont (n:ℕ) : Continuous (h n) := continuous_iff_continuousAt.mpr fun s=>(d n s).continuousAt
  have pos (n:ℕ) : 0≤W n := intervalIntegral.integral_nonneg lp.le fun s _=>sq_nonneg _
  have mean (n:ℕ) : (∫s in 0..L,h (n+1) s)=0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _=>d n s) ((cont (n+1)).intervalIntegrable ..),per n,sub_self]
  have step (n:ℕ) : W (n+1)≤(L^2/36)*W (n+2) := by
    have w := LowBending.periodic_wirtinger lp (h (n+1)) (h (n+2)) (per _) (d _) (cont _) (mean n)
    have c : (36:ℝ)≤(2*Real.pi)^2 := by nlinarith only [Real.pi_gt_three,sq_nonneg (Real.pi-3)]
    have m := mul_le_mul_of_nonneg_right c (pos (n+1))
    change (2*Real.pi)^2*W (n+1) ≤ L^2*W (n+2) at w
    linarith only [w,m]
  have summed (n:ℕ) : W 1≤(L^2/36)^n*W (n+1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have a := mul_le_mul_of_nonneg_left (step n) (pow_nonneg (by positivity : 0≤L^2/36) n)
      calc
        _ ≤ (L^2/36)^n*W (n+1) := ih
        _ ≤ _ := a.trans_eq (by rw [pow_succ]; ring)
  have topw : W 5≤L*B^2 := by
    have m := intervalIntegral.integral_mono_on (μ:=volume) (f:=fun s=>‖h 5 s‖^2) lp.le
      (((cont 5).norm.pow 2).intervalIntegrable 0 L) (intervalIntegrable_const (c:=B^2))
      (fun s hs=>pow_le_pow_left₀ (norm_nonneg _) (top s hs) 2)
    simpa only [intervalIntegral.integral_const,smul_eq_mul,sub_zero] using m
  have osc := period_oscillation_square lp (per 0) (d 0) (cont 1) hx hy
  change 4*‖h 0 y-h 0 x‖^2 ≤ L*W 1 at osc
  have m := mul_le_mul_of_nonneg_left topw (pow_nonneg (by positivity : 0≤L^2/36) 4)
  have chain := (summed 4).trans m
  exact (osc.trans (mul_le_mul_of_nonneg_left chain lp.le)).trans_eq (by ring)

end ClosedSimilarity.CurvatureStrip
#print axioms ClosedSimilarity.CurvatureStrip.fifth_periodic_oscillation
