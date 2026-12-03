import SolitonClassification.CubicGap
import SolitonClassification.SingleValuedForce

noncomputable section
open Set Filter MeasureTheory
namespace ClosedSimilarity.PeriodicSupportProfile
variable {a b L : ℝ} (u : PeriodicSupportProfile a b L)

/-- A constant force gives constant curvature, including the zero-slope case. -/
theorem constant_curvature_of_constant_force (hL : 0<L) {d : ℝ} (force : ∀s,u.force s=d) :
    ∃k,∀s,u.k s=k := by
  by_contra non
  have hb : b=0 := u.angular_rate_zero_of_continuous_force_law hL non (G:=fun _=>d) continuous_const force
  subst b
  have ha:=u.dilation_pos hL
  have pp (s : ℝ) : u.p s = -d/a := by
    apply (eq_div_iff ha.ne').mpr
    have h:=force s
    dsimp [PeriodicSupportProfile.force] at h
    linarith
  have eqp : u.p=fun _=> -d/a := funext pp
  have kq (s : ℝ) : u.k s*u.q s=0 := by
    have dz : HasDerivAt u.p 0 s := by rw [eqp];exact hasDerivAt_const s _
    have h:=(u.dp s).unique dz
    linarith
  obtain ⟨t,_,top⟩:=isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hL.le) (u.continuous_q.pow 2).continuousOn
  have highest (s : ℝ) : u.q s^2≤u.q t^2 := by
    obtain ⟨r,hr,eq⟩:=u.periodic_q.exists_mem_Ico₀ hL s
    rw [eq]
    exact top ⟨hr.1,hr.2.le⟩
  have loc : IsLocalMax (fun s=>u.q s^2) t := Filter.Eventually.of_forall highest
  have dh:=loc.hasDerivAt_eq_zero ((u.dq t).pow 2)
  have qt : u.q t=0 := by
    simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat] at dh
    linear_combination dh/2 - u.p t*kq t
  have qq : u.q=fun _=>0 := funext fun s=>by
    have h:=highest s
    rw [qt] at h
    nlinarith [sq_nonneg (u.q s)]
  have kp (s : ℝ) : u.k s*u.p s = -1 := by
    have dz : HasDerivAt u.q 0 s := by rw [qq];exact hasDerivAt_const s _
    linarith only [(u.dq s).unique dz]
  have p0 : -d/a ≠ 0 := by
    intro h
    have h0:=kp 0
    rw [pp 0,h,mul_zero] at h0
    norm_num at h0
  apply non
  exact ⟨-1/(-d/a),fun s=>(eq_div_iff p0).mpr (by simpa only [pp] using kp s)⟩

theorem curvature_constant_of_affine_force (hL : 0<L) {slope offset : ℝ}
    (law : ∀t,u.force t=slope*u.k t+offset) : ∃k,∀t,u.k t=k := by
  by_cases zero : slope=0
  · apply u.constant_curvature_of_constant_force hL (d:=offset)
    simpa only [zero,zero_mul,zero_add] using law
  · exact u.constant_curvature_of_affine_force hL zero law

private lemma positive_square_integral {f : ℝ→ℝ} (hL : 0<L) (cf : Continuous f)
    (period : Function.Periodic f L) (non : ¬∀s,f s=0) : 0<∫s in 0..L,f s^2 := by
  by_contra! bad
  have hn:=intervalIntegral.integral_nonneg_of_forall (μ:=volume) hL.le (fun s=>sq_nonneg (f s))
  have zero := continuous_nonneg_zero_of_integral_zero hL (cf.pow 2) (fun s _=>sq_nonneg (f s)) (le_antisymm bad hn)
  apply non
  intro s
  obtain ⟨r,hr,eq⟩:=period.exists_mem_Ico₀ hL s
  exact eq.trans (sq_eq_zero_iff.mp (zero r ⟨hr.1,hr.2.le⟩))

/-- The Gram form for 1, curvature and force is positive definite on each
noncircular periodic physical support. -/
theorem affine_residual_positive (hL : 0<L) (non : ¬∃c,∀s,u.k s=c)
    (A B C : ℝ) (coeff : A≠0 ∨ B≠0 ∨ C≠0) :
    0<∫s in 0..L,(A + B*u.k s + C*u.force s)^2 := by
  have perF : Function.Periodic u.force L := fun t=>by
    simp only [PeriodicSupportProfile.force,u.periodic_p t,u.periodic_q t]
  apply positive_square_integral (f:=fun s=>A+B*u.k s+C*u.force s) hL
    ((continuous_const.add (u.continuous_k.const_mul B)).add
    (u.continuous_force.const_mul C)) (fun t=>by simp only [u.periodic_k t,perF t])
  intro hz
  by_cases c : C=0
  · by_cases b : B=0
    · have z:=hz 0
      simp only [b,c,zero_mul,add_zero] at z
      tauto
    · apply non
      exact ⟨-A/B,fun s=>(eq_div_iff b).mpr (by
        have h:=hz s
        simp only [c,zero_mul,add_zero] at h
        linarith)⟩
  · apply non
    apply u.curvature_constant_of_affine_force hL (slope:=-B/C) (offset:=-A/C)
    intro s
    field_simp [c]
    linarith only [hz s]

#print axioms affine_residual_positive
end ClosedSimilarity.PeriodicSupportProfile
