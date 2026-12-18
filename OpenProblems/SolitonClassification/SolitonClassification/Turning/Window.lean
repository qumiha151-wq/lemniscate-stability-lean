import SolitonClassification.Turning.Coarse

/-! # Integration on reflected windows -/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
open Real
open ClosedSimilarity.Paired
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Turning

theorem part_sq {f : ℝ → ℝ} (p : Function.Periodic f tau) (c : Continuous f) (s : ℝ)
    {h : ℝ} (l : 0 ≤ h) (r : h ≤ π) :
    (∫ t in (0:ℝ)..h, f (s+t)^2+f (s-t)^2) ≤ raw f^2 := by
  have i := c.fun_pow 2
  have q : Function.Periodic (fun t => f t^2) tau := p.comp (fun t => t^2)
  have j : Continuous (fun t => f (s+t)^2) := by fun_prop
  have k : Continuous (fun t => f (s-t)^2) := by fun_prop
  rw [intervalIntegral.integral_add (j.intervalIntegrable _ _) (k.intervalIntegrable _ _),
    intervalIntegral.integral_comp_add_left (f:=fun t => f t^2),
    intervalIntegral.integral_comp_sub_left (f:=fun t => f t^2),add_zero,sub_zero,add_comm,
    intervalIntegral.integral_add_adjacent_intervals (i.intervalIntegrable _ _) (i.intervalIntegrable _ _)]
  have a : s+h ≤ s-h+tau := by unfold tau;linarith
  have b := intervalIntegral.integral_mono_interval (μ:=volume) (le_refl (s-h)) (show s-h ≤ s+h by linarith)
    a (f:=fun t => f t^2) (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    (i.intervalIntegrable _ _)
  rw [q.intervalIntegral_add_eq (s-h) 0,zero_add,←usq] at b
  exact b

def sample (h σ : ℝ) (w f : ℝ → ℝ) (s : ℝ) :=
  ∫ t in (0:ℝ)..h,w t*(f (s+t)+σ*f (s-t))

theorem pair_le {σ : ℝ} (q : σ^2=1) (a b : ℝ) :
    (a+σ*b)^2 ≤ 2*(a^2+b^2) := by
  linarith only [sq_nonneg (a-σ*b),congrArg (fun z => z*b^2) q]

end ClosedSimilarity.Turning

namespace ClosedSimilarity.Turning

theorem sample_bound {f w : ℝ → ℝ} (p : Function.Periodic f tau) (c : Continuous f)
    (cw : Continuous w) {σ h M : ℝ} (q : σ^2=1) (l : 0 ≤ h) (r : h ≤ π)
    (m : 0 ≤ M) (b : 2*(∫ t in (0:ℝ)..h, w t^2) ≤ M^2) (s : ℝ) :
    |sample h σ w f s| ≤ M*raw f := by
  let g (t : ℝ) := f (s+t)+σ*f (s-t)
  have cg : Continuous g := by unfold g;fun_prop
  have v : Continuous (fun t => 2*(f (s+t)^2+f (s-t)^2)) := by fun_prop
  have i := intervalIntegral.integral_mono_on (μ:=volume) l
    ((cg.fun_pow 2).intervalIntegrable _ _) (v.intervalIntegrable _ _) (fun t _ => pair_le q _ _)
  rw [intervalIntegral.integral_const_mul] at i
  have j : (∫ t in (0:ℝ)..h,g t^2) ≤ 2*raw f^2 := by
    linarith only [part_sq p c s l r,i]
  have e := mul_le_mul b j
    (intervalIntegral.integral_nonneg l (fun _ _ => sq_nonneg _)) (sq_nonneg _)
  apply abs_le_of_sq_le_sq _ (mul_nonneg m (un _))
  rw [mul_pow]
  apply (LowBending.interval_integral_mul_sq_le cw cg l).trans
  linarith only [e]

theorem sample_sub {f g w : ℝ → ℝ} (cf : Continuous f) (cg : Continuous g)
    (cw : Continuous w) (h σ s : ℝ) :
    sample h σ w (fun t => f t-g t) s=sample h σ w f s-sample h σ w g s := by
  have p : Continuous (fun t => w t*(f (s+t)+σ*f (s-t))) := by fun_prop
  have q : Continuous (fun t => w t*(g (s+t)+σ*g (s-t))) := by fun_prop
  unfold sample
  rw [←intervalIntegral.integral_sub (p.intervalIntegrable _ _) (q.intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr;intro t _;dsimp only;ring

end ClosedSimilarity.Turning

namespace ClosedSimilarity.Turning

/-- Twice integrate by parts with a kernel clamped at the
outer end. No regularity of the reflected kernel is needed. -/
theorem clamped {w u m f v a : ℝ → ℝ} {h : ℝ}
    (dw : ∀ t, HasDerivAt w (u t) t) (du : ∀ t, HasDerivAt u (m t) t)
    (cm : Continuous m) (wh : w h=0) (uh : u h=0)
    (df : ∀ t, HasDerivAt f (v t) t) (dv : ∀ t, HasDerivAt v (a t) t) (ca : Continuous a) :
    (∫ t in (0:ℝ)..h,m t*f t)-(∫ t in (0:ℝ)..h,w t*a t) = w 0*v 0-u 0*f 0 := by
  have p := cont df
  have r := cont dw
  let F (t : ℝ) := u t*f t-w t*v t
  let G (t : ℝ) := m t*f t-w t*a t
  have d (t : ℝ) : HasDerivAt F (G t) t := by
    apply (((du t).mul (df t)).sub ((dw t).mul (dv t))).congr_deriv
    unfold G;ring
  rw [←intervalIntegral.integral_sub ((cm.fun_mul p).intervalIntegrable _ _)
    ((r.fun_mul ca).intervalIntegrable _ _),primitive d (by unfold G;fun_prop)]
  unfold F;rw [wh,uh];ring

structure Kernel (h : ℝ) (w u m : ℝ → ℝ) : Prop where
  first : ∀ t, HasDerivAt w (u t) t
  second : ∀ t, HasDerivAt u (m t) t
  cm : Continuous m
  wh : w h=0
  uh : u h=0

end ClosedSimilarity.Turning

namespace ClosedSimilarity.Turning

theorem reflected {f g : ℝ → ℝ} (d : ∀ t, HasDerivAt f (g t) t) (s σ t : ℝ) :
    HasDerivAt (fun x => f (s+x)+σ*f (s-x)) (g (s+t)-σ*g (s-t)) t := by
  have p := (d (s+t)).comp t ((hasDerivAt_id' t).const_add s)
  have q := (d (s-t)).comp t ((hasDerivAt_id' t).const_sub s)
  apply (p.add (q.const_mul σ)).congr_deriv
  ring

theorem Jet.combine {f v a w u m : ℝ → ℝ} {h : ℝ} (z : Jet f v a)
    (r : Kernel h w u m) (σ s : ℝ) :
    sample h σ m f s-sample h σ w a s =
      w 0*((1-σ)*v s)-u 0*((1+σ)*f s) := by
  have p := z.ca
  have i (t : ℝ) : HasDerivAt (fun x => v (s+x)-σ*v (s-x)) (a (s+t)+σ*a (s-t)) t := by
    simpa only [neg_mul,sub_neg_eq_add,←sub_eq_add_neg] using reflected z.dv s (-σ) t
  have l := clamped r.first r.second r.cm r.wh r.uh (reflected z.dk s σ) i
    (by fun_prop)
  simp only [add_zero,sub_zero] at l
  unfold sample
  rw [l];ring

end ClosedSimilarity.Turning

#print axioms ClosedSimilarity.Turning.part_sq
#print axioms ClosedSimilarity.Turning.pair_le
#print axioms ClosedSimilarity.Turning.sample_bound
#print axioms ClosedSimilarity.Turning.sample_sub
#print axioms ClosedSimilarity.Turning.clamped
#print axioms ClosedSimilarity.Turning.reflected
#print axioms ClosedSimilarity.Turning.Jet.combine
