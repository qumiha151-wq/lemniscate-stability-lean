import LengthGrowth.ActualFlow.PhaseProfile

noncomputable section
namespace LengthGrowth.PhaseLimit.RelativeProfile

/-- Resolve the two real oscillator components in the harmonic clock. -/
private theorem component {a w : ℝ} (wp : 0 < w) (wa : w^2=a)
    (x p : ℝ → ℝ) (dx : ∀ s, HasDerivAt x (p s) s)
    (dp : ∀ s, HasDerivAt p (-a*x s) s) (s : ℝ) :
    x s = x 0*Real.cos (w*s) + p 0/w*Real.sin (w*s) ∧
    p s = -w*x 0*Real.sin (w*s) + p 0*Real.cos (w*s) := by
  let u t := x t - (x 0*Real.cos (w*t) + p 0/w*Real.sin (w*t))
  let v t := p t - (-w*x 0*Real.sin (w*t) + p 0*Real.cos (w*t))
  have dw (t : ℝ) : HasDerivAt (fun r => w*r) w t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul w
  have du (t : ℝ) : HasDerivAt u (v t) t := by
    apply ((dx t).sub (((dw t).cos.const_mul (x 0)).add
      ((dw t).sin.const_mul (p 0/w)))).congr_deriv
    dsimp only [v]
    field_simp
  have dv (t : ℝ) : HasDerivAt v (-a*u t) t := by
    apply ((dp t).sub (((dw t).sin.const_mul (-w*x 0)).add
      ((dw t).cos.const_mul (p 0)))).congr_deriv
    dsimp only [u]
    rw [←wa]
    field_simp
    ring
  have dE (t : ℝ) : HasDerivAt (fun r => (v r)^2+a*(u r)^2) 0 t := by
    apply (((dv t).pow 2).add (((du t).pow 2).const_mul a)).congr_deriv
    norm_num
    ring
  have e := is_const_of_deriv_eq_zero (fun t => (dE t).differentiableAt)
    (fun t => (dE t).deriv) s 0
  have u0 : u 0 = 0 := by simp [u]
  have v0 : v 0 = 0 := by simp [v]
  change v s^2+a*u s^2=v 0^2+a*u 0^2 at e
  rw [u0,v0] at e
  have ap : 0 < a := wa ▸ pow_pos wp 2
  have uv : u s = 0 := by
    by_contra h
    linarith only [e,sq_nonneg (v s),mul_pos ap (sq_pos_of_ne_zero h)]
  have vv : v s = 0 := by
    rw [uv] at e
    nlinarith only [e]
  exact ⟨sub_eq_zero.mp uv,sub_eq_zero.mp vv⟩

variable {a b H : ℝ} (z : RelativeProfile a b H)

/-- Every solution with periodic position, periodic velocity and no rest
points is a nondegenerate centered ellipse in harmonic time. Nonzero
rotation forces a circle, and zero rotation forces zero phase translation. -/
theorem ellipse :
    ∃ w : ℝ, 0 < w ∧ w^2=a ∧ z.x 0*z.q 0-z.y 0*z.p 0 ≠ 0 ∧
      (∀ s, z.x s = z.x 0*Real.cos (w*s)+z.p 0/w*Real.sin (w*s) ∧
            z.y s = z.y 0*Real.cos (w*s)+z.q 0/w*Real.sin (w*s)) ∧
      (b ≠ 0 → ∀ s, z.x s^2+z.y s^2=z.x 0^2+z.y 0^2) ∧
      (b = 0 → H = 0) := by
  let w := Real.sqrt a
  have wp : 0 < w := Real.sqrt_pos.mpr z.expands
  have wa : w^2=a := Real.sq_sqrt z.expands.le
  have xs := component wp wa z.x z.p z.dx (fun t => (z.harmonic t).1)
  have ys := component wp wa z.y z.q z.dy (fun t => (z.harmonic t).2)
  refine ⟨w,wp,wa,?_,fun s => ⟨(xs s).1,(ys s).1⟩,z.circle_of_rotation,?_⟩
  · intro flat
    let f (s : ℝ) := z.p 0*z.x s + z.q 0*z.y s
    have df (s : ℝ) : HasDerivAt f (z.p 0*z.p s+z.q 0*z.q s) s :=
      ((z.dx s).const_mul (z.p 0)).add ((z.dy s).const_mul (z.q 0))
    have eq : f 0 = f z.L := by
      have h : f (0+z.L) = f 0 := by simp only [f,z.px 0,z.py 0]
      simpa only [zero_add] using h.symm
    obtain ⟨s,_,perp⟩ := exists_hasDerivAt_eq_zero z.lp
      (show Continuous f from continuous_iff_continuousAt.mpr fun x =>
        (df x).continuousAt).continuousOn eq (fun x _ => df x)
    have par : z.p 0*z.q s - z.q 0*z.p s = 0 := by
      rw [(xs s).2,(ys s).2]
      linear_combination w*Real.sin (w*s)*flat
    have eq0 : (z.p 0^2+z.q 0^2)*(z.p s^2+z.q s^2) = 0 := by
      linear_combination (z.p 0*z.p s+z.q 0*z.q s)*perp + (z.p 0*z.q s-z.q 0*z.p s)*par
    exact (mul_pos (z.nv 0) (z.nv s)).ne' eq0
  · intro h
    simpa only [h,zero_mul] using (z.balance 0).1.symm

end LengthGrowth.PhaseLimit.RelativeProfile
#print axioms LengthGrowth.PhaseLimit.RelativeProfile.ellipse
