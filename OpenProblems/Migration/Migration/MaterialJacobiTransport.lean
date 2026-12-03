import Migration.MaterialJacobiEnergy

noncomputable section
open Set MeasureTheory
open scoped ContDiff
set_option backward.isDefEq.respectTransparency false
namespace MigrationGeometry.Flow.SmoothPeriodicImmersion
variable {J : Set ℝ}
theorem scalarJacobiEnergy_growth {E R : ℝ→ℝ} {a b K : ℝ} (ab : a≤b)
    (cont : ContinuousOn E (Icc a b))
    (rate : ∀t∈Ioo a b,HasDerivAt E (R t) t) (bound : ∀t∈Ioo a b,R t≤K*E t) :
    E b≤E a*Real.exp (K*(b-a)) := by
  let Q:=fun t=>Real.exp (-K*(t-a))
  let H:=fun t=>E t*Q t
  have dq (t : ℝ) : HasDerivAt Q (Q t*(-K)) t := by
    apply ((((hasDerivAt_id t).sub_const a).const_mul (-K)).exp).congr_deriv
    change Real.exp (-K*(t-a))*(-K*1)=Real.exp (-K*(t-a))*(-K)
    ring
  have dh (t : ℝ) (h : t∈Ioo a b) : HasDerivAt H (R t*Q t+E t*(Q t*(-K))) t :=
    (rate t h).mul (dq t)
  have anti : AntitoneOn H (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b)
    · exact cont.mul (fun t _=>(dq t).continuousAt.continuousWithinAt)
    · rw [interior_Icc]
      exact fun t h=>(dh t h).differentiableAt.differentiableWithinAt
    · intro t h
      rw [interior_Icc] at h
      rw [(dh t h).deriv]
      have k:=mul_le_mul_of_nonneg_right (bound t h) (Real.exp_pos (-K*(t-a))).le
      change R t*Q t≤K*E t*Q t at k
      linarith only [k]
  have h:=anti (show a∈Icc a b from ⟨le_rfl,ab⟩) (show b∈Icc a b from ⟨ab,le_rfl⟩) ab
  dsimp only [H,Q] at h
  rw [sub_self,mul_zero,Real.exp_zero,mul_one,neg_mul,Real.exp_neg,←div_eq_mul_inv] at h
  exact (div_le_iff₀ (Real.exp_pos _)).mp h

theorem materialLaunchNorm_growth (B : ℝ→SmoothPeriodicImmersion J)
    {r a b K : ℝ} (ab : a≤b) (cont : ContinuousOn (physicalLaunchEnergy B r) (Icc a b))
    (o : ∀t, t∈Ioo a b→MaterialObservation B r t)
    (spectral : ∀t,t∈Ioo a b→materialJacobiForm B r t≤2*K*physicalLaunchEnergy B r t) :
    Real.sqrt (2*physicalLaunchEnergy B r b) ≤
      Real.sqrt (2*physicalLaunchEnergy B r a)*Real.exp (K*(b-a)) := by
  let E:=physicalLaunchEnergy B r
  let R:=fun t=>deriv E t
  have rate (t : ℝ) (h : t∈Ioo a b) : HasDerivAt E (materialJacobiForm B r t) t :=
    (o t h).hasDerivAt
  have sh:=scalarJacobiEnergy_growth (E:=E) (R:=R) (K:=2*K) ab cont
    (fun t h=>(rate t h).differentiableAt.hasDerivAt)
    (fun t h=>by change deriv E t≤_; rw [(rate t h).deriv]; exact spectral t h)
  have pos (t : ℝ) : 0≤E t := by
    apply intervalIntegral.integral_nonneg (B r).period_pos.le
    intro u _
    change 0≤(launchNormal B r t u)^2/2*‖deriv ((B r).position t) u‖
    positivity
  have id : Real.exp (2*K*(b-a)) = (Real.exp (K*(b-a)))^2 := by
    rw [←Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [id] at sh
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)).mp
  rw [Real.sq_sqrt (mul_nonneg (by norm_num) (pos b)),mul_pow,
    Real.sq_sqrt (mul_nonneg (by norm_num) (pos a))]
  linarith only [sh]

/-- Integrate the physical propagation estimate over the launch labels of one
slab. Older launches start the slab at a, newer ones start at their own clock
time. The integral of the newly launched norms is charged once. -/
theorem materialJacobiSlab_recurrence (B : ℝ→SmoothPeriodicImmersion J) (θ : ℝ→ℝ)
    {r₀ r₁ r₂ a b K load : ℝ} (h01 : r₀≤r₁) (h12 : r₁≤r₂) (ab : a≤b) (Kpos : 0≤K)
    (old : ∀r∈Icc r₀ r₁,θ r≤a) (fresh : ∀r∈Icc r₁ r₂,θ r∈Icc a b)
    (cont : ∀r∈Icc r₀ r₂,ContinuousOn (physicalLaunchEnergy B r) (Icc (max a (θ r)) b))
    (o : ∀r, r∈Icc r₀ r₂→∀t, t∈Ioo (max a (θ r)) b→MaterialObservation B r t)
    (spectral : ∀r,r∈Icc r₀ r₂→∀t,t∈Ioo (max a (θ r)) b→
      materialJacobiForm B r t≤2*K*physicalLaunchEnergy B r t)
    (firstInt : IntervalIntegrable (fun r=>physicalLaunchNorm B r a) volume r₀ r₁)
    (lastInt : IntervalIntegrable (fun r=>physicalLaunchNorm B r b) volume r₀ r₂)
    (sourceInt : IntervalIntegrable (fun r=>physicalLaunchNorm B r (θ r)) volume r₁ r₂)
    (source : (∫r in r₁..r₂,physicalLaunchNorm B r (θ r))≤load) :
    (∫r in r₀..r₂,physicalLaunchNorm B r b) ≤
      ((∫r in r₀..r₁,physicalLaunchNorm B r a)+load)*Real.exp (K*(b-a)) := by
  let G:=Real.exp (K*(b-a))
  have gp : 0≤G:=(Real.exp_pos _).le
  have h02:=h01.trans h12
  have inc1 : uIcc r₀ r₁⊆uIcc r₀ r₂ := by
    rw [uIcc_of_le h01,uIcc_of_le h02]
    exact Icc_subset_Icc le_rfl h12
  have inc2 : uIcc r₁ r₂⊆uIcc r₀ r₂ := by
    rw [uIcc_of_le h12,uIcc_of_le h02]
    exact Icc_subset_Icc h01 le_rfl
  have last₁:=lastInt.mono_set inc1
  have last₂:=lastInt.mono_set inc2
  have bound (r : ℝ) (hr : r∈Icc r₀ r₂) (hb : max a (θ r)≤b) :
      physicalLaunchNorm B r b≤physicalLaunchNorm B r (max a (θ r))*G := by
    have p:=materialLaunchNorm_growth B hb (cont r hr) (o r hr) (spectral r hr)
    have gain : Real.exp (K*(b-max a (θ r)))≤G :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_left (le_max_left _ _) _) Kpos)
    exact p.trans (mul_le_mul_of_nonneg_left gain (Real.sqrt_nonneg _))
  have left:=intervalIntegral.integral_mono_on (μ:=volume) h01 last₁ (firstInt.mul_const G)
    (fun r hr=>by
      have h:=old r hr
      simpa only [max_eq_left h] using bound r ⟨hr.1,hr.2.trans h12⟩ (max_le ab (h.trans ab)))
  have right:=intervalIntegral.integral_mono_on (μ:=volume) h12 last₂ (sourceInt.mul_const G)
    (fun r hr=>by
      have h:=fresh r hr
      simpa only [max_eq_right h.1] using bound r ⟨h01.trans hr.1,hr.2⟩ (max_le ab h.2))
  rw [intervalIntegral.integral_mul_const] at left right
  rw [←intervalIntegral.integral_add_adjacent_intervals last₁ last₂,add_mul]
  exact add_le_add left (right.trans (mul_le_mul_of_nonneg_right source gp))

end MigrationGeometry.Flow.SmoothPeriodicImmersion
#print axioms MigrationGeometry.Flow.SmoothPeriodicImmersion.materialJacobiSlab_recurrence
