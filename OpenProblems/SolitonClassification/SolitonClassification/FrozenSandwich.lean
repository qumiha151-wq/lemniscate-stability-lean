import SolitonClassification.FrozenIncoming

/-! Comparison with two forced oscillators on the incoming half-turn.
The projection is evaluated in arclength, including its limit at minus infinity. -/
noncomputable section
open Filter Set Real
open scoped Topology
namespace ClosedSimilarity.FrozenStress.Incoming
variable {z : Orbit} (u : Incoming z)

/-- Project onto the final angle to keep the sine kernel nonnegative. -/
private theorem projection (x : ℝ) (arc : u.arc x) {e v r : ℝ → ℝ}
    (de : ∀ t, HasDerivAt e (z.k t * v t) t)
    (dv : ∀ t, HasDerivAt v (r t - z.k t * e t) t)
    (e0 : Tendsto e atBot (𝓝 0)) (v0 : Tendsto v atBot (𝓝 0))
    (hr : ∀ t ≤ x, 0 ≤ r t) : 0 ≤ e x := by
  let a (t : ℝ) := u.θ x - u.θ t
  let w (t : ℝ) := e t * cos (a t) + v t * sin (a t)
  have da (t : ℝ) : HasDerivAt a (-z.k t) t := (u.dθ t).const_sub _
  have dw (t : ℝ) : HasDerivAt w (r t * sin (a t)) t := by
    apply (((de t).mul (da t).cos).add ((dv t).mul (da t).sin)).congr_deriv
    ring
  have aa : Tendsto a atBot (𝓝 (u.θ x)) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := u.θ x)).sub u.angle
  have init : Tendsto w atBot (𝓝 0) := by
    simpa only [Function.comp_def,zero_mul,zero_add] using
      (e0.mul ((Real.continuous_cos.tendsto _).comp aa)).add
        (v0.mul ((Real.continuous_sin.tendsto _).comp aa))
  have ta : MonotoneOn u.θ (Iic x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Iic x)
      (fun t _ => (u.dθ t).continuousAt.continuousWithinAt)
      (fun t _ => (u.dθ t).differentiableAt.differentiableWithinAt)
    intro t ht
    rw [(u.dθ t).deriv]
    exact (arc t (mem_Iic.mp (interior_subset ht))).2.2.le
  have mw : MonotoneOn w (Iic x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Iic x)
      (fun t _ => (dw t).continuousAt.continuousWithinAt)
      (fun t _ => (dw t).differentiableAt.differentiableWithinAt)
    intro t ht
    have tx : t ≤ x := mem_Iic.mp (interior_subset ht)
    rw [(dw t).deriv]
    apply mul_nonneg (hr t tx)
    exact sin_nonneg_of_nonneg_of_le_pi
      (sub_nonneg.mpr (ta tx (le_refl x) tx))
      ((sub_le_self _ (arc t tx).1.le).trans (arc x le_rfl).2.1)
  have px : 0 ≤ w x := by
    apply le_of_tendsto init
    filter_upwards [eventually_le_atBot x] with t ht
    exact mw ht (le_refl x) ht
  simpa [w,a] using px

/-- The half-angle forcing gives a lower barrier, with an arbitrary multiplier
on the actual curvature energy. -/
theorem low_comparison (x : ℝ) (arc : u.arc x) (C : ℝ)
    (h : ∀ t ≤ x, z.k t * cos (u.θ t / 2) ≤ C * z.f t) :
    u.low x ≤ C * (z.k x ^ 2 / 2) := by
  let e (t : ℝ) := C * (z.k t ^ 2 / 2) - u.low t
  let v (t : ℝ) := C * z.v t - 4/3 * (z.f t - sin (u.θ t / 2) / 2)
  let r (t : ℝ) := C * z.f t - z.k t * cos (u.θ t / 2)
  have de (t : ℝ) : HasDerivAt e (z.k t * v t) t := by
    have dl := ((((u.dθ t).div_const 2).cos).sub (z.g_hasDerivAt t)).const_mul (4/3)
    apply (((((z.dk t).pow 2).div_const 2).const_mul C).sub dl).congr_deriv
    unfold v
    ring
  have dv (t : ℝ) : HasDerivAt v (r t - z.k t * e t) t := by
    have dl := ((z.f_hasDerivAt t).sub ((((u.dθ t).div_const 2).sin).div_const 2)).const_mul (4/3)
    apply (((z.dv t).const_mul C).sub dl).congr_deriv
    unfold r e low Orbit.f
    ring
  have at0 : Tendsto (fun t => u.θ t / 2) atBot (𝓝 0) := by
    simpa only [zero_div] using u.angle.div_const 2
  have e0 : Tendsto e atBot (𝓝 0) := by
    have d := (((Real.continuous_cos.tendsto _).comp at0).sub
      ((Real.continuous_cos.tendsto _).comp u.angle)).const_mul (4/3)
    simpa [e,low,u.gc,Function.comp_def] using
      ((((u.curv.pow 2).div_const 2).const_mul C).sub d)
  have v0 : Tendsto v atBot (𝓝 0) := by
    have d := (((Real.continuous_sin.tendsto _).comp u.angle).sub
      (((Real.continuous_sin.tendsto _).comp at0).div_const 2)).const_mul (4/3)
    simpa [v,u.fs,Function.comp_def] using ((u.slope.const_mul C).sub d)
  exact sub_nonneg.mp (u.projection x arc de dv e0 v0 (fun t ht => sub_nonneg.mpr (h t ht)))

/-- Constant angular forcing gives the complementary upper barrier. -/
theorem high_comparison (x : ℝ) (arc : u.arc x) (C : ℝ)
    (h : ∀ t ≤ x, z.f t ≤ C * z.k t) :
    z.k x ^ 2 / 2 ≤ C * (1 - z.g x) := by
  let e (t : ℝ) := C * (1 - z.g t) - z.k t ^ 2 / 2
  let v (t : ℝ) := C * z.f t - z.v t
  let r (t : ℝ) := C * z.k t - z.f t
  have de (t : ℝ) : HasDerivAt e (z.k t * v t) t := by
    apply ((((z.g_hasDerivAt t).const_sub 1).const_mul C).sub
        (((z.dk t).pow 2).div_const 2)).congr_deriv
    unfold v
    ring
  have dv (t : ℝ) : HasDerivAt v (r t - z.k t * e t) t := by
    apply (((z.f_hasDerivAt t).const_mul C).sub (z.dv t)).congr_deriv
    unfold r e Orbit.f
    ring
  have e0 : Tendsto e atBot (𝓝 0) := by
    have d := ((tendsto_const_nhds (x := (1:ℝ))).sub
      ((Real.continuous_cos.tendsto _).comp u.angle)).const_mul C
    simpa [e,u.gc,Function.comp_def] using d.sub ((u.curv.pow 2).div_const 2)
  have v0 : Tendsto v atBot (𝓝 0) := by
    simpa [v,u.fs,Function.comp_def] using
      ((((Real.continuous_sin.tendsto _).comp u.angle).const_mul C).sub u.slope)
  exact sub_nonneg.mp (u.projection x arc de dv e0 v0 (fun t ht => sub_nonneg.mpr (h t ht)))

end ClosedSimilarity.FrozenStress.Incoming
#print axioms ClosedSimilarity.FrozenStress.Incoming.low_comparison
#print axioms ClosedSimilarity.FrozenStress.Incoming.high_comparison
