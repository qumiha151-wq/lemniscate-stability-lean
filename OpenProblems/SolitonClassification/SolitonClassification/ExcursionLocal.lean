import SolitonClassification.ExcursionTaylor

noncomputable section
open MeasureTheory Set
namespace ClosedSimilarity.ExcursionWindow

/-- Local expenditure of the nonnegative curvature/force density, from the
actual scalar differential equation and a one-sided curvature bound. -/
theorem local_window {x d j e : ℝ → ℝ} {α s : ℝ}
    (dx : ∀t, HasDerivAt x (d t) t) (dd : ∀t, HasDerivAt d (j t) t)
    (cj : Continuous j) (ce : Continuous e)
    (equation : ∀t, α*j t+H (x t)=e t)
    (alo : 7/5 ≤ α) (ahi : α ≤ 3/2)
    (lo : ∀t, -751/1000 ≤ x t) (hs : x s < -3/4) :
    1/125 < ∫t in s-1..s+1, cost (x t) (e t) := by
  let A := fun t => cost (x t) (e t)
  have cx := continuous_iff_continuousAt.mpr fun t => (dx t).continuousAt
  have ca : Continuous A := by dsimp [A,cost]; fun_prop
  have pos (t) : 0 ≤ A t := by dsimp [A,cost]; positivity
  have esq (t) : (e t)^2 ≤ A t := by
    dsimp [A,cost]
    exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (le_max_right ..))
  by_contra! hsmall
  change (∫t in s-1..s+1,A t) ≤ 1/125 at hsmall
  have sub {a b : ℝ} (ha : s-1 ≤ a) (ab : a≤b) (hb : b≤s+1) :
      (∫t in a..b,A t) ≤ 1/125 :=
    (intervalIntegral.integral_mono_interval ha ab hb (Filter.Eventually.of_forall pos)
      (ca.intervalIntegrable ..)).trans hsmall
  have up {a b : ℝ} (ha : s-1 ≤ a) (ab : a≤b) (hb : b≤s+1) :=
    taylor_both (a:=a) (b:=b) (B:=11/10) (C:=5/2) ab (fun t=>(dx t).const_mul α)
      (fun t=>(dd t).const_mul α) (cj.const_mul α) ca pos (by norm_num)
      (fun t _=>by
        have h:=lower_acceleration (x t) (by linarith [lo t])
        nlinarith only [h,equation t,sq_nonneg (e t-1/5),esq t]) (sub ha ab hb)
  have left:= (up (a:=s-1/16) (b:=s) (by linarith) (by linarith) (by linarith)).2
  have right:= (up (a:=s) (b:=s+1/16) (by linarith) (by linarith) (by linarith)).1
  have hneg : α*(x s) ≤ α*(-3/4) := mul_le_mul_of_nonneg_left hs.le (by linarith)
  have scaledLo (t) : α*(-751/1000) ≤ α*x t := mul_le_mul_of_nonneg_left (lo t) (by linarith)
  have slope : -(79/1000) ≤ α*d s ∧ α*d s ≤ 79/1000 := by
    constructor <;> linarith only [left,right,hneg,scaledLo (s-1/16),scaledLo (s+1/16),ahi]
  have region {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 7/10) : x (s+t) ≤ -1/2 ∧ x (s-t) ≤ -1/2 := by
    have p:=(up (a:=s) (b:=s+t) (by linarith) (by linarith) (by linarith)).1
    have m:=(up (a:=s-t) (b:=s) (by linarith) (by linarith) (by linarith)).2
    have sq : t^2 ≤ (7/10)^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr ht') (by linarith : 0≤7/10+t)]
    have p1:=mul_le_mul_of_nonneg_left slope.2 ht
    have m1:=mul_le_mul_of_nonneg_left slope.1 ht
    constructor
    · apply (le_of_mul_le_mul_left (a:=α) (by nlinarith only [p,p1,ht',sq,hneg,alo]) (by linarith) :
        x (s+t) ≤ -1/2)
    · apply (le_of_mul_le_mul_left (a:=α) (by nlinarith only [m,m1,ht',sq,hneg,alo]) (by linarith) :
        x (s-t) ≤ -1/2)
  have low {t : ℝ} (ht : t∈Icc (s-7/10) (s+7/10)) : x t ≤ -1/2 := by
    by_cases h : s≤t
    · simpa using (region (t:=t-s) (by linarith) (by linarith [ht.2])).1
    · simpa using (region (t:=s-t) (by linarith) (by linarith [ht.1])).2
  have down {a b : ℝ} (ha : s-7/10 ≤ a) (ab : a≤b) (hb : b≤s+7/10) :=
    taylor_both (a:=a) (b:=b) (B:= -13/40) (C:=5) ab (fun t=>(dx t).const_mul (-α))
      (fun t=>(dd t).const_mul (-α)) (cj.const_mul (-α)) ca pos (by norm_num)
      (fun t ht=>by
        have h:=forcing_on_low_band (low ⟨ha.trans ht.1,ht.2.trans hb⟩)
        nlinarith only [h,equation t,sq_nonneg (e t+1/10),esq t])
      (sub (by linarith) ab (by linarith))
  have near (t : ℝ) (ht : t∈Icc (1/2:ℝ) (7/10)) :
      1/40 ≤ x (s+t)+x (s-t)+3/2 := by
    have p:=(down (a:=s) (b:=s+t) (by linarith) (by linarith [ht.1]) (by linarith [ht.2])).1
    have m:=(down (a:=s-t) (b:=s) (by linarith [ht.2]) (by linarith [ht.1]) (by linarith)).2
    have sq:=mul_nonneg (sub_nonneg.mpr ht.1) (by linarith [ht.1] : 0≤t)
    by_contra! h
    have bad:=mul_lt_mul_of_pos_left h (by linarith : 0<α)
    nlinarith only [p,m,sq,ht.1,bad,scaledLo s,ahi]
  have point (u : ℝ) (hu : x u ≤ -1/2) : x u+3/4 ≤ (4/9)*A u := by
    by_cases h : 0≤x u+3/4
    · have m : 9/4≤(x u-1)^2 := by nlinarith [sq_nonneg (x u+1/2)]
      dsimp [A,cost]
      rw [max_eq_left h]
      nlinarith only [mul_nonneg (sub_nonneg.mpr m) h, sq_nonneg (e u)]
    · linarith [pos u]
  have pplus : Continuous (fun t=>A (s+t)) := ca.comp (continuous_const.add continuous_id)
  have pminus : Continuous (fun t=>A (s-t)) := ca.comp (continuous_const.sub continuous_id)
  have int := intervalIntegral.integral_mono_on (μ:=volume) (a:=(1/2:ℝ)) (b:=7/10)
    (f:=fun _ : ℝ => (1/40:ℝ)) (g:=fun t => (4/9)*(A (s+t)+A (s-t)))
    (by norm_num) (continuous_const.intervalIntegrable ..)
    (((pplus.add pminus).const_mul (4/9)).intervalIntegrable ..)
    (fun t ht=>by
      have r:=region (t:=t) (by linarith [ht.1]) ht.2
      linarith only [near t ht, point (s+t) r.1, point (s-t) r.2])
  rw [intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (pplus.intervalIntegrable ..) (pminus.intervalIntegrable ..),
    intervalIntegral.integral_comp_add_left,intervalIntegral.integral_comp_sub_left] at int
  have hp:=intervalIntegral.integral_mono_interval (μ:=volume) (a:=s+1/2) (b:=s+7/10)
    (c:=s) (d:=s+1) (by linarith) (by linarith) (by linarith) (Filter.Eventually.of_forall pos) (ca.intervalIntegrable ..)
  have hm:=intervalIntegral.integral_mono_interval (μ:=volume) (a:=s-7/10) (b:=s-1/2)
    (c:=s-1) (d:=s) (by linarith) (by linarith) (by linarith) (Filter.Eventually.of_forall pos) (ca.intervalIntegrable ..)
  have both:=intervalIntegral.integral_add_adjacent_intervals (μ:=volume) (ca.intervalIntegrable (s-1) s)
    (ca.intervalIntegrable s (s+1))
  linarith only [int,hp,hm,both,hsmall]

end ClosedSimilarity.ExcursionWindow
#print axioms ClosedSimilarity.ExcursionWindow.local_window
