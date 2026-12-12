import SolitonClassification.RotationReflection

noncomputable section
open Real MeasureTheory Set
namespace ClosedSimilarity.BernAdj.Reflection

private theorem primitive {l : ℝ} {f : ℝ → ℝ} (cf : Continuous f) (s : ℝ) :
    HasDerivAt (fun x => ∫ t in l..x,f t) (f s) s :=
  intervalIntegral.integral_hasDerivAt_right (cf.intervalIntegrable l s)
    cf.stronglyMeasurable.stronglyMeasurableAtFilter cf.continuousAt

/-- Integrate the triangular variance by differentiating the variance
of the running interval. This avoids any change of order of integration. -/
theorem triangle {l r : ℝ} {w m : ℝ → ℝ} (cw : Continuous w) (cm : Continuous m) (lr : l ≤ r)
    (pt : ∀ s ∈ Icc l r, w s ≤ (s-l)*(∫ t in l..s,(m s - m t)^2)) :
    (∫ s in l..r,w s) ≤ (r-l)^2 * (∫ s in l..r,m s^2) -
      (r-l) * (∫ s in l..r,m s)^2 := by
  let F := fun s => ∫ t in l..s,m t
  let G := fun s => ∫ t in l..s,m t^2
  let A := fun s => (s-l)*G s - F s^2
  let V := fun s => ∫ t in l..s,(m s - m t)^2
  have var (s : ℝ) : V s = (s-l)*m s^2 - 2*m s*F s + G s := by
    have i : IntervalIntegrable (fun _ => m s^2) volume l s := intervalIntegrable_const
    have j : IntervalIntegrable (fun t => 2*m s*m t) volume l s := (cm.const_mul _).intervalIntegrable ..
    dsimp only [V,F,G]
    simp_rw [sub_sq]
    have k : IntervalIntegrable (fun t => m t^2) volume l s := (cm.pow 2).intervalIntegrable ..
    rw [intervalIntegral.integral_add (i.sub j) k,
      intervalIntegral.integral_sub i j,intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul,smul_eq_mul]
  have dA (s : ℝ) : HasDerivAt A (V s) s := by
    have dF : HasDerivAt F (m s) s := primitive cm s
    have dG : HasDerivAt G (m s^2) s := primitive (cm.pow 2) s
    apply ((((hasDerivAt_id' s).sub_const l).mul dG).sub (dF.pow 2)).congr_deriv
    rw [var];ring
  let H := fun s => (r-l)*A s - ∫ t in l..s,w t
  have dH (s : ℝ) : HasDerivAt H ((r-l)*V s-w s) s :=
    ((dA s).const_mul _).sub (primitive cw s)
  have inc : MonotoneOn H (Icc l r) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc l r)
      (fun s _ => (dH s).continuousAt.continuousWithinAt)
      (fun s _ => (dH s).differentiableAt.differentiableWithinAt)
    rw [interior_Icc]
    intro s hs
    rw [(dH s).deriv]
    have pos : 0 ≤ V s := intervalIntegral.integral_nonneg hs.1.le (fun _ _ => sq_nonneg _)
    exact sub_nonneg.mpr ((pt s (Ioo_subset_Icc_self hs)).trans
      (mul_le_mul_of_nonneg_right (sub_le_sub_right hs.2.le _) pos))
  have diff := inc (left_mem_Icc.mpr lr) (right_mem_Icc.mpr lr) lr
  simp only [H,A,G,F,intervalIntegral.integral_same] at diff
  linarith only [diff]

private theorem double_half {l r : ℝ} {f : ℝ → ℝ} (cf : Continuous f)
    (even : ∀ s, f (l+r-s) = f s) :
    (∫ s in l..r,f s) = 2 * (∫ s in l..(l+r)/2,f s) := by
  have e : (∫ s in l..(l+r)/2,f s) = (∫ s in (l+r)/2..r,f s) := by
    calc
      _ = ∫ s in l..(l+r)/2,f (l+r-s) := by simp_rw [even]
      _ = _ := by rw [intervalIntegral.integral_comp_sub_left,show l+r-(l+r)/2 = (l+r)/2 by ring,
        show l+r-l = r by ring]
  have add := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    (cf.intervalIntegrable l ((l+r)/2)) (cf.intervalIntegrable ((l+r)/2) r)
  linarith only [e,add]

theorem symm_continuous {l r : ℝ} {f : ℝ → ℝ} (cf : Continuous f) : Continuous (symmPart l r f) :=
  (cf.add (cf.comp (continuous_const.sub continuous_id))).div_const _

theorem anti_continuous {l r : ℝ} {f : ℝ → ℝ} (cf : Continuous f) : Continuous (antiPart l r f) :=
  (cf.sub (cf.comp (continuous_const.sub continuous_id))).div_const _

theorem symm_reflect {l r : ℝ} (f : ℝ → ℝ) (s : ℝ) :
    symmPart l r f (l+r-s) = symmPart l r f s := by
  dsimp only [symmPart]
  rw [sub_sub_cancel];ring

theorem anti_reflect {l r : ℝ} (f : ℝ → ℝ) (s : ℝ) :
    antiPart l r f (l+r-s) = -antiPart l r f s := by
  dsimp only [antiPart]
  rw [sub_sub_cancel];ring

/-- On any centered returning arc the reflected supports are bounded by
the variance of the even angle. Arbitrary angle offsets are allowed. -/
theorem support_variance {a b L l r : ℝ} (z : PeriodicSupportProfile a b L)
    {θ : ℝ → ℝ} (dθ : ∀ s, HasDerivAt θ (z.k s) s) (lr : l ≤ r)
    (pl : z.p l = 0) (ql : z.q l = 0) (pr : z.p r = 0) (qr : z.q r = 0) :
    (∫ s in l..r,symmPart l r z.q s ^2) + (∫ s in l..r,antiPart l r z.p s ^2) ≤
      (r-l)^2/4 * (∫ s in l..r,symmPart l r θ s ^2) -
      (r-l)/4 * (∫ s in l..r,symmPart l r θ s)^2 := by
  let w := fun s => symmPart l r z.q s ^2 + antiPart l r z.p s ^2
  let m := symmPart l r θ
  have cθ : Continuous θ := continuous_iff_continuousAt.mpr fun s => (dθ s).continuousAt
  have cm : Continuous m := symm_continuous cθ
  have cm2 : Continuous (fun s => m s ^2) := cm.pow 2
  have cq : Continuous (fun s => symmPart l r z.q s ^2) := (symm_continuous z.continuous_q).pow 2
  have cp : Continuous (fun s => antiPart l r z.p s ^2) := (anti_continuous z.continuous_p).pow 2
  have cw : Continuous w := cq.add cp
  have ew (s : ℝ) : w (l+r-s) = w s := by
    dsimp only [w]
    rw [symm_reflect,anti_reflect,neg_sq]
  have em (s : ℝ) : m (l+r-s) = m s := symm_reflect _ _
  have em2 (s : ℝ) : m (l+r-s)^2 = m s^2 := by rw [em]
  have bound := triangle cw cm (by linarith : l ≤ (l+r)/2)
    (fun s hs => pointwise z dθ pl ql pr qr hs.1)
  rw [←intervalIntegral.integral_add (cq.intervalIntegrable ..) (cp.intervalIntegrable ..)]
  change (∫ s in l..r,w s) ≤ (r-l)^2/4 * (∫ s in l..r,m s ^2) - (r-l)/4 * (∫ s in l..r,m s)^2
  rw [double_half cw ew,double_half cm2 em2,double_half cm em]
  linarith only [bound]

end ClosedSimilarity.BernAdj.Reflection
#print axioms ClosedSimilarity.BernAdj.Reflection.support_variance
