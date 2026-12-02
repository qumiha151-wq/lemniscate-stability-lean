import Migration.BendingVariation

/-! Vertical normal velocity from the four ordinary material-coordinate jets at
a horizontal tangent. The speed may vary with the material parameter. -/

noncomputable section
open scoped ContDiff
set_option backward.isDefEq.respectTransparency false
namespace MigrationGeometry.Flow

private theorem projected_jets (f g a b c T N k v w : ℝ → ℝ)
    (hf : ∀ u, HasDerivAt f (g u * T u) u)
    (hg : ∀ u, HasDerivAt g (a u) u) (ha : ∀ u, HasDerivAt a (b u) u)
    (hb : ∀ u, HasDerivAt b (c u) u)
    (ht : ∀ u, HasDerivAt T (g u * k u * N u) u)
    (hn : ∀ u, HasDerivAt N (-(g u * k u) * T u) u)
    (hk : ∀ u, HasDerivAt k (g u * v u) u)
    (hv : ∀ u, HasDerivAt v (g u * w u) u) (u : ℝ) :
    deriv f u = g u*T u ∧
    deriv (deriv f) u = a u*T u+g u^2*k u*N u ∧
    deriv (deriv (deriv f)) u = (b u-g u^3*k u^2)*T u+
        (3*g u*a u*k u+g u^3*v u)*N u ∧
    deriv (deriv (deriv (deriv f))) u =
        (c u-6*g u^2*a u*k u^2-3*g u^4*k u*v u)*T u+
        ((4*g u*b u+3*a u^2)*k u-g u^4*k u^3+
            6*g u^2*a u*v u+g u^4*w u)*N u := by
  have p : deriv f = fun i => g i*T i := funext fun i => (hf i).deriv
  have q : deriv (deriv f) = fun i => a i*T i+g i^2*k i*N i := by
    funext i
    rw [p]
    change deriv (g*T) i = _
    rw [((hg i).mul (ht i)).deriv]
    ring
  have r : deriv (deriv (deriv f)) = fun i =>
      (b i-g i^3*k i^2)*T i+(3*g i*a i*k i+g i^3*v i)*N i := by
    funext i
    rw [q]
    change deriv (a*T + g^2*k*N) i = _
    rw [(((ha i).mul (ht i)).add ((((hg i).pow 2).mul (hk i)).mul (hn i))).deriv]
    simp only [Pi.pow_apply, Pi.mul_apply]
    ring
  refine ⟨congrFun p u,congrFun q u,congrFun r u,?_⟩
  have htpart := ((hb u).sub (((hg u).pow 3).mul ((hk u).pow 2))).mul (ht u)
  have hnpart := ((((((hg u).const_mul 3).mul (ha u)).mul (hk u)).add
      (((hg u).pow 3).mul (hv u))).mul (hn u))
  rw [r]
  change deriv ((b-g^3*k^2)*T+((fun y => 3*g y)*a*k+g^3*v)*N) u = _
  rw [(htpart.add hnpart).deriv]
  simp only [Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply]
  ring

private theorem actual_jets {γ : ℝ → ℂ} (hs : ContDiff ℝ ∞ γ)
    (hi : ∀ u, deriv γ u ≠ 0) (P : ℂ →L[ℝ] ℝ) (u : ℝ) :
    let g := speed γ
    let a := deriv g
    let b := deriv a
    let k := curvature γ
    let v := curvatureGradient γ
    let T := P (tangent γ u)
    let N := P (normal γ u)
    let f := fun i => P (γ i)
    deriv f u = g u*T ∧
    deriv (deriv f) u = a u*T+g u^2*k u*N ∧
    deriv (deriv (deriv f)) u = (b u-g u^3*k u^2)*T+
        (3*g u*a u*k u+g u^3*v u)*N ∧
    deriv (deriv (deriv (deriv f))) u =
        (deriv b u-6*g u^2*a u*k u^2-3*g u^4*k u*v u)*T+
        ((4*g u*b u+3*a u^2)*k u-g u^4*k u^3+
            6*g u^2*a u*v u+g u^4*curvatureSecond γ u)*N := by
  dsimp only
  apply projected_jets
  · intro i
    have h := P.hasFDerivAt.comp_hasDerivAt i (position_hasDerivAt hs hi i)
    rw [map_smul] at h
    exact h
  · exact fun i => ((speed_smooth hs hi).differentiable (by simp) i).hasDerivAt
  · exact fun i => ((contDiff_infty_iff_deriv.mp (speed_smooth hs hi)).2.differentiable (by simp) i).hasDerivAt
  · exact fun i => ((contDiff_infty_iff_deriv.mp
      (contDiff_infty_iff_deriv.mp (speed_smooth hs hi)).2).2.differentiable (by simp) i).hasDerivAt
  · intro i
    have h := P.hasFDerivAt.comp_hasDerivAt i (tangent_hasDerivAt hs hi i)
    simpa only [Function.comp_def, ← Complex.real_smul, map_smul, smul_eq_mul] using h
  · intro i
    have h := P.hasFDerivAt.comp_hasDerivAt i (normal_hasDerivAt hs hi i)
    simpa only [Function.comp_def, ← Complex.ofReal_neg, ← Complex.real_smul,
      map_smul, smul_eq_mul] using h
  · exact curvature_hasDerivAt hs hi
  · exact curvatureGradient_hasDerivAt hs hi

/-- At any horizontal tangent, the actual signed vertical normal velocity,
in either orientation, is this rational expression in material derivatives. -/
theorem vertical_velocity_at_horizontal {γ : ℝ → ℂ} (hs : ContDiff ℝ ∞ γ)
    (hi : ∀ u, deriv γ u ≠ 0) (u : ℝ)
    (hy : deriv (fun i => (γ i).im) u = 0) :
    let x := fun i => (γ i).re
    let y := fun i => (γ i).im
    let p := deriv x u
    let q := deriv (deriv x) u
    let r := deriv (deriv (deriv x)) u
    let Q := deriv (deriv y) u
    let R := deriv (deriv (deriv y)) u
    let S := deriv (deriv (deriv (deriv y))) u;
    -(force γ u)*(normal γ u).im =
      (-2*p^2*S+12*p*q*R+(8*p*r-30*q^2+5*Q^2)*Q)/(2*p^6) := by
  dsimp only
  obtain ⟨px,qx,rx,_⟩ := actual_jets hs hi Complex.reCLM u
  obtain ⟨py,qy,ry,sy⟩ := actual_jets hs hi Complex.imCLM u
  simp only [Complex.reCLM_apply] at px qx rx
  simp only [Complex.imCLM_apply] at py qy ry sy
  have hg := speed_pos hi u
  have ht : (tangent γ u).im = 0 := (mul_eq_zero.mp (py.symm.trans hy)).resolve_left hg.ne'
  have hu : (tangent γ u).re^2 = 1 := by
    have h := Complex.sq_norm (tangent γ u)
    rw [tangent_unit hi u] at h
    simpa [Complex.normSq_apply,ht,pow_two] using h.symm
  have sign : (tangent γ u).re = 1 ∨ (tangent γ u).re = -1 := by
    have hh : ((tangent γ u).re-1)*((tangent γ u).re+1) = 0 := by nlinarith [hu]
    rcases mul_eq_zero.mp hh with h | h
    · left; linarith
    · right; linarith
  have nre : (normal γ u).re = 0 := by simp [normal, Complex.mul_re, ht]
  have nim : (normal γ u).im = (tangent γ u).re := by simp [normal, Complex.mul_im]
  rw [px,qx,rx,qy,ry,sy,nim,nre,ht,force]
  rcases sign with h | h <;> rw [h] <;> field_simp [hg.ne'] <;> ring

#print axioms vertical_velocity_at_horizontal
end MigrationGeometry.Flow
