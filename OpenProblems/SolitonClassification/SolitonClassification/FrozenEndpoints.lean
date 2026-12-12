import SolitonClassification.FrozenIncoming

/-! The two stress components at the first opposite tangent. The comparison
for the transverse component switches at the perpendicular tangent. -/

noncomputable section
open Filter Set Real
open scoped Topology
namespace ClosedSimilarity.FrozenStress.Incoming

variable {z : Orbit} (u : Incoming z)

private def heightModel (t : ℝ) : ℝ := 4/3 * (1 - cos (u.θ t/2)^3)
private def sideModel (t : ℝ) : ℝ := -2*sin (u.θ t/2) + 4/3*sin (u.θ t/2)^3

private theorem heightModel_rate (t : ℝ) :
    HasDerivAt u.heightModel (z.f t * (z.k t * cos (u.θ t/2))) t := by
  have fs : z.f t = 2 * sin (u.θ t/2) * cos (u.θ t/2) := by
    rw [u.fs,← sin_two_mul,show 2 * (u.θ t/2) = u.θ t by ring]
  apply (((hasDerivAt_const t (1:ℝ)).sub
    (((u.dθ t).div_const 2).cos.pow 3)).const_mul (4/3)).congr_deriv
  rw [fs]
  ring

private theorem sideModel_rate (t : ℝ) :
    HasDerivAt u.sideModel (-(z.k t * cos (u.θ t/2)) * z.g t) t := by
  have gc : z.g t = 1 - 2 * sin (u.θ t/2)^2 := by
    rw [u.gc,← cos_two_mul_eq_one_sub,show 2 * (u.θ t/2) = u.θ t by ring]
  have d := ((u.dθ t).div_const 2).sin
  apply ((d.const_mul (-2)).add ((d.pow 3).const_mul (4/3))).congr_deriv
  rw [gc]
  ring

private theorem increasing_on {D : Set ℝ} (cv : Convex ℝ D) {G : ℝ → ℝ}
    (rate : ∀ t ∈ D, ∃ v : ℝ, 0 ≤ v ∧ HasDerivAt G v t) : MonotoneOn G D := by
  apply monotoneOn_of_deriv_nonneg cv
  · intro t ht
    obtain ⟨_,_,d⟩ := rate t ht
    exact d.continuousAt.continuousWithinAt
  · intro t ht
    obtain ⟨_,_,d⟩ := rate t (interior_subset ht)
    exact d.differentiableAt.differentiableWithinAt
  · intro t ht
    obtain ⟨v,hv,d⟩ := rate t (interior_subset ht)
    rwa [d.deriv]

private theorem compare_from_zero {x : ℝ} {G : ℝ → ℝ} (lim : Tendsto G atBot (𝓝 0))
    (rate : ∀ t ≤ x, ∃ v : ℝ, 0 ≤ v ∧ HasDerivAt G v t) : 0 ≤ G x := by
  have mono := increasing_on (convex_Iic x) (G := G) rate
  exact le_of_tendsto lim ((eventually_le_atBot x).mono fun t ht =>
    mono (mem_Iic.mpr ht) (mem_Iic.mpr le_rfl) ht)

private theorem incoming_limits :
    Tendsto z.h atBot (𝓝 0) ∧ Tendsto z.B atBot (𝓝 0) ∧
    Tendsto u.heightModel atBot (𝓝 0) ∧ Tendsto u.sideModel atBot (𝓝 0) := by
  have p0 : Tendsto z.p atBot (𝓝 0) := by
    have eq : z.p = fun t => -sin (u.θ t) := by
      funext t
      have f := u.fs t
      unfold Orbit.f at f
      rw [← f,neg_neg]
    rw [eq]
    simpa only [Function.comp_def,sin_zero,neg_zero] using
      ((continuous_sin.tendsto 0).comp u.angle).neg
  have q0 : Tendsto z.q atBot (𝓝 1) := by
    have eq : z.q = fun t => cos (u.θ t) := funext u.gc
    rw [eq]
    simpa only [Function.comp_def,cos_zero] using (continuous_cos.tendsto 0).comp u.angle
  have half : Tendsto (fun t => u.θ t/2) atBot (𝓝 0) := by simpa using u.angle.div_const 2
  have hs := (continuous_sin.tendsto 0).comp half
  have hc := (continuous_cos.tendsto 0).comp half
  have cur := (u.curv.pow 2).div_const 2
  refine ⟨?_,?_,?_,?_⟩
  · change Tendsto (fun t => -(z.k t^2/2*z.q t+z.v t*z.p t)) atBot (𝓝 0)
    simpa using ((cur.mul q0).add (u.slope.mul p0)).neg
  · change Tendsto (fun t => z.k t^2/2*z.p t-z.v t*z.q t) atBot (𝓝 0)
    simpa using (cur.mul p0).sub (u.slope.mul q0)
  · change Tendsto (fun t => 4/3 * (1 - cos (u.θ t/2)^3)) atBot (𝓝 0)
    simpa [Function.comp_def] using
      (((tendsto_const_nhds (x := (1:ℝ))).sub (hc.pow 3)).const_mul (4/3))
  · change Tendsto (fun t => -2*sin (u.θ t/2) + 4/3*sin (u.θ t/2)^3) atBot (𝓝 0)
    simpa [Function.comp_def] using
      (hs.const_mul (-2)).add ((hs.pow 3).const_mul (4/3))

/-- Bounds at the opposite tangent, using the two half-angle inequalities
on the incoming arc and only the four limiting data at its negative end. -/
theorem section_bounds (x : ℝ) (arc : u.arc x) (endp : u.θ x = π)
    (ratio : ∀ t ≤ x, z.k t*cos (u.θ t/2) ≤ z.f t ∧
        z.f t ≤ 1.225*z.k t*cos (u.θ t/2)) :
    4/3 ≤ z.h x ∧ z.h x ≤ 1.64 ∧ z.B x ≤ -0.6 := by
  obtain ⟨h0,b0,H0,B0⟩ := u.incoming_limits
  have fp (t : ℝ) (ht : t ≤ x) : 0 ≤ z.f t := by
    rw [u.fs]
    exact sin_nonneg_of_nonneg_of_le_pi (arc t ht).1.le (arc t ht).2.1
  have hl : 0 ≤ z.h x - u.heightModel x := by
    apply compare_from_zero (G := fun t => z.h t - u.heightModel t)
      (by simpa only [sub_zero] using h0.sub H0)
    intro t ht
    refine ⟨_,?_,(z.h_hasDerivAt t).sub (u.heightModel_rate t)⟩
    rw [sq]
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (ratio t ht).1 (fp t ht))
  have hu : 0 ≤ 1.225*u.heightModel x - z.h x := by
    apply compare_from_zero (G := fun t => 1.225*u.heightModel t - z.h t)
      (by simpa only [mul_zero,sub_zero] using (H0.const_mul 1.225).sub h0)
    intro t ht
    refine ⟨_,?_,((u.heightModel_rate t).const_mul 1.225).sub (z.h_hasDerivAt t)⟩
    linarith only [mul_le_mul_of_nonneg_left (ratio t ht).2 (fp t ht)]
  have hx : u.heightModel x = 4/3 := by
    rw [heightModel,endp,cos_pi_div_two]
    norm_num
  refine ⟨by linarith only [hl,hx],by linarith only [hu,hx],?_⟩
  have mono : MonotoneOn u.θ (Iic x) :=
    increasing_on (convex_Iic x) fun t ht => ⟨_,(arc t ht).2.2.le,u.dθ t⟩
  obtain ⟨s,hs,low⟩ := ((eventually_le_atBot x).and
    (u.angle.eventually (gt_mem_nhds (by positivity : (0:ℝ) < π/2)))).exists
  have ct : ContinuousOn u.θ (Icc s x) :=
    fun t _ => (u.dθ t).continuousAt.continuousWithinAt
  obtain ⟨m,hm,mid⟩ := intermediate_value_Icc hs ct
    (show π/2 ∈ Icc (u.θ s) (u.θ x) from ⟨low.le,by rw [endp]; linarith [pi_pos]⟩)
  have first : 0 ≤ u.sideModel m - z.B m := by
    apply compare_from_zero (G := fun t => u.sideModel t - z.B t)
      (by simpa only [sub_zero] using B0.sub b0)
    intro t ht
    have tx := ht.trans hm.2
    have le : u.θ t ≤ π/2 := (mono tx hm.2 ht).trans_eq mid
    have pos : 0 ≤ z.g t := by
      rw [u.gc]
      exact cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [(arc t tx).1,pi_pos]) le
    refine ⟨_,?_,(u.sideModel_rate t).sub (z.B_hasDerivAt t)⟩
    linarith only [mul_le_mul_of_nonneg_right (ratio t tx).1 pos]
  have last : MonotoneOn (fun t => 1.225*u.sideModel t - z.B t) (Icc m x) := by
    apply increasing_on (convex_Icc m x)
    intro t ht
    have ge : π/2 ≤ u.θ t := mid.symm.le.trans (mono hm.2 ht.2 ht.1)
    have neg : z.g t ≤ 0 := by
      rw [u.gc]
      exact cos_nonpos_of_pi_div_two_le_of_le ge (by linarith [(arc t ht.2).2.1,pi_pos])
    refine ⟨_,?_,((u.sideModel_rate t).const_mul 1.225).sub (z.B_hasDerivAt t)⟩
    linarith only [mul_le_mul_of_nonpos_right (ratio t ht.2).2 neg]
  have inc : 1.225*u.sideModel m - z.B m ≤ 1.225*u.sideModel x - z.B x :=
    last (left_mem_Icc.mpr hm.2) (right_mem_Icc.mpr hm.2) hm.2
  have bx : u.sideModel x = -2/3 := by
    rw [sideModel,endp,sin_pi_div_two]
    norm_num
  have sq : (Real.sqrt 2)^2 = (2:ℝ) := Real.sq_sqrt (by norm_num)
  have bm : u.sideModel m = -2 * Real.sqrt 2 / 3 := by
    rw [sideModel,mid,show π/2/2 = π/4 by ring,sin_pi_div_four]
    linear_combination Real.sqrt 2 / 6 * sq
  have root : Real.sqrt 2 ≤ 1.42 := by nlinarith only [sq]
  linarith only [inc,first,bm,bx,root]

end ClosedSimilarity.FrozenStress.Incoming

#print axioms ClosedSimilarity.FrozenStress.Incoming.section_bounds
