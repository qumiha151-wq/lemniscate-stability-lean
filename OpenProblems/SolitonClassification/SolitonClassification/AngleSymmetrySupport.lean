import SolitonClassification.CenteredHalfSign

noncomputable section
open Set
namespace ClosedSimilarity.PeriodicSupportProfile
variable {a b L : ℝ} (z : PeriodicSupportProfile a b L)

/-- A change of arclength with derivative ±1 that reverses the curvature
also reverses the force. -/
private theorem anti_force {J : ℝ → ℝ} {e : ℝ} (de : ∀ s, HasDerivAt J e s)
    (unit : e^2 = 1) (rev : ∀ s, z.k (J s) = -z.k s) (s : ℝ) :
    z.force (J s) = -z.force s := by
  have v (t : ℝ) : z.v (J t)*e = -z.v t := by
    have h : HasDerivAt (fun u => z.k (J u)) (z.v (J t)*e) t :=
      (z.dk (J t)).comp t (de t)
    simp_rw [rev] at h
    exact h.unique (z.dk t).neg
  have step : HasDerivAt (fun t => z.v (J t)*e)
      ((-(z.k (J s))^3/2-a*z.p (J s)-b*z.q (J s))*e*e) s :=
    ((z.dv (J s)).comp s (de s)).mul_const _
  simp_rw [v] at step
  have eq := step.unique (z.dv s).neg
  rw [mul_assoc,←sq,unit,mul_one,rev] at eq
  unfold force
  linarith only [eq]

private theorem curvature_zero {d : ℝ} (hd : 0 < d)
    (shift : ∀ s, z.k (s+d) = -z.k s) : ∃ s, z.k s = 0 := by
  have e : z.k d = -z.k 0 := by simpa using shift 0
  by_cases h : z.k 0 ≤ 0
  · obtain ⟨s,_,hs⟩ := intermediate_value_Icc hd.le z.continuous_k.continuousOn
      (show (0:ℝ) ∈ Icc (z.k 0) (z.k d) from ⟨h,by linarith⟩)
    exact ⟨s,hs⟩
  · obtain ⟨s,_,hs⟩ := intermediate_value_Icc' hd.le z.continuous_k.continuousOn
      (show (0:ℝ) ∈ Icc (z.k d) (z.k 0) from ⟨by linarith,by linarith⟩)
    exact ⟨s,hs⟩

/-- At every curvature zero, F' = -b. Anti-periodicity of F gives
opposite derivatives at a pair of such zeros. -/
theorem rotation_zero_of_anti_shift {d : ℝ} (hd : 0 < d)
    (shift : ∀ s, z.k (s+d) = -z.k s) : b = 0 := by
  have add (s : ℝ) : HasDerivAt (fun t => t+d) 1 s := (hasDerivAt_id' s).add_const _
  have forceShift := z.anti_force add (by norm_num) shift
  obtain ⟨s,hs⟩ := z.curvature_zero hd shift
  have zero (t : ℝ) (ht : z.k t = 0) : HasDerivAt z.force (-b) t := by
    apply (((z.dp t).const_mul (-a)).sub ((z.dq t).const_mul b)).congr_deriv
    rw [ht];ring
  have hj := zero (s+d) (by rw [shift,hs,neg_zero])
  have step := hj.comp s (add s)
  change HasDerivAt (fun t => z.force (t+d)) (-b*1) s at step
  simp_rw [forceShift] at step
  linarith only [step.unique (zero s hs).neg]

/-- Two homogeneous support components in the kernel of a fixed nonzero
projection vanish. Their squared radius is constant and the frame turns
somewhere because the original profile closes. -/
private theorem support_kernel (hL : 0 < L) {P Q : ℝ → ℝ}
    (dP : ∀ s, HasDerivAt P (-z.k s*Q s) s) (dQ : ∀ s, HasDerivAt Q (z.k s*P s) s)
    (eq : ∀ s, a*P s+b*Q s = 0) : ∀ s, P s = 0 ∧ Q s = 0 := by
  have moving : ∃ t,z.k t ≠ 0 := by
    by_contra! zero
    have h := z.integral_kp
    simp [zero] at h
    linarith only [h,hL]
  obtain ⟨t,ht⟩ := moving
  have der : HasDerivAt (fun s => a*P s+b*Q s) (z.k t * (b*P t-a*Q t)) t := by
    apply (((dP t).const_mul a).add ((dQ t).const_mul b)).congr_deriv
    ring
  simp_rw [eq] at der
  have h := (mul_eq_zero.mp (der.unique (hasDerivAt_const t (0:ℝ)))).resolve_left ht
  have ha := z.dilation_pos hL
  have s : a*(P t^2 + Q t^2) = 0 := by
    linear_combination P t * (eq t) - Q t * h
  have zt := (mul_eq_zero.mp s).resolve_left ha.ne'
  have d (u : ℝ) : HasDerivAt (fun s => P s^2 + Q s^2) 0 u := by
    apply (((dP u).pow 2).add ((dQ u).pow 2)).congr_deriv
    ring
  intro u
  have r : P u^2+Q u^2 = 0 :=
    (is_const_of_deriv_eq_zero (fun v => (d v).differentiableAt) (fun v => (d v).deriv) u t).trans zt
  constructor
  · nlinarith only [r,sq_nonneg (Q u)]
  · nlinarith only [r,sq_nonneg (P u)]

/-- Signed-curvature reversal determines both support coordinates.
The parameter e distinguishes reflection of arclength and a shift. -/
private theorem anti_support (hL : 0 < L) {J : ℝ → ℝ} {e : ℝ}
    (de : ∀ s, HasDerivAt J e s) (unit : e^2 = 1)
    (rev : ∀ s,z.k (J s) = -z.k s) (compat : b = 0 ∨ e = -1) :
    ∀ s,z.p s + z.p (J s) = 0 ∧ z.q s - e*z.q (J s) = 0 := by
  let P := fun s => z.p s + z.p (J s)
  let Q := fun s => z.q s - e*z.q (J s)
  have dP (s : ℝ) : HasDerivAt P (-z.k s*Q s) s := by
    apply ((z.dp s).add ((z.dp (J s)).comp s (de s))).congr_deriv
    dsimp only [Q]
    rw [rev];ring
  have dQ (s : ℝ) : HasDerivAt Q (z.k s*P s) s := by
    apply ((z.dq s).sub (((z.dq (J s)).comp s (de s)).const_mul e)).congr_deriv
    dsimp only [P]
    rw [rev]
    linear_combination (z.k s*z.p (J s)-1)*unit
  apply z.support_kernel hL dP dQ
  intro s
  have f := z.anti_force de unit rev s
  dsimp only [P,Q,force] at f ⊢
  rcases compat with h|h
  · subst b
    linarith only [f]
  · rw [h]
    linarith only [f]

theorem support_of_anti_shift (hL : 0 < L) {d : ℝ} (hd : 0 < d)
    (shift : ∀ s,z.k (s+d) = -z.k s) :
    b = 0 ∧ ∀ s,z.p (s+d) = -z.p s ∧ z.q (s+d) = z.q s := by
  have hb := z.rotation_zero_of_anti_shift hd shift
  have add (s : ℝ) : HasDerivAt (fun t => t+d) 1 s := (hasDerivAt_id' s).add_const _
  refine ⟨hb,fun s => ?_⟩
  obtain ⟨p,q⟩ := z.anti_support hL add (by norm_num) shift (.inl hb) s
  exact ⟨by linarith only [p],by linarith only [q]⟩

theorem center_of_odd_curvature (hL : 0 < L) {l : ℝ}
    (rev : ∀ s,z.k (2*l-s) = -z.k s) :
    z.k l = 0 ∧ z.p l = 0 ∧ z.q l = 0 := by
  have sub (s : ℝ) : HasDerivAt (fun t => 2*l-t) (-1) s := (hasDerivAt_id' s).const_sub _
  obtain ⟨p,q⟩ := z.anti_support hL sub (by norm_num) rev (.inr rfl) l
  have k := rev l
  rw [show 2*l-l=l by ring] at k p q
  exact ⟨by linarith only [k],by linarith only [p],by linarith only [q]⟩

end ClosedSimilarity.PeriodicSupportProfile
#print axioms ClosedSimilarity.PeriodicSupportProfile.support_of_anti_shift
#print axioms ClosedSimilarity.PeriodicSupportProfile.center_of_odd_curvature
