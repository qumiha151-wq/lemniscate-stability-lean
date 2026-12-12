import SolitonClassification.AngleSymmetrySupport

noncomputable section
namespace ClosedSimilarity.PeriodicSupportProfile
variable {a b L A B M : ℝ} (z : PeriodicSupportProfile a b L)

/-- The angular component can be read off at any inflection. -/
theorem inflection_force_rate {s : ℝ} (hs : z.k s = 0) :
    HasDerivAt z.force (-b) s := by
  apply (((z.dp s).const_mul (-a)).sub ((z.dq s).const_mul b)).congr_deriv
  rw [hs]
  ring

/-- The two curves may have different centers and different dilation
rates. Only their signed curvature, measured in arclength, is compared.
The sign of the curvature and the direction of arclength are independent. -/
theorem angular_comparison (w : PeriodicSupportProfile A B M)
    {s c e : ℝ} (hs : z.k s = 0) {J : ℝ → ℝ}
    (de : ∀ t, HasDerivAt J e t) (unit : e^2 = 1) (sign : c^2 = 1)
    (agree : ∀ t, w.k (J t) = c*z.k t) : B*e = c*b := by
  have dv (t : ℝ) : w.v (J t)*e = c*z.v t := by
    have h : HasDerivAt (fun u => w.k (J u)) (w.v (J t)*e) t :=
      (w.dk _).comp t (de t)
    simp_rw [agree] at h
    exact h.unique ((z.dk t).const_mul c)
  have f (t : ℝ) : w.force (J t) = c*z.force t := by
    have h : HasDerivAt (fun u => w.v (J u)*e)
        ((-(w.k (J t))^3/2-A*w.p (J t)-B*w.q (J t))*e*e) t :=
      ((w.dv (J t)).comp t (de t)).mul_const e
    simp_rw [dv] at h
    have q := h.unique ((z.dv t).const_mul c)
    rw [mul_assoc,←sq,unit,mul_one,agree,mul_pow,show c^3 = c by
      rw [pow_succ,sign,one_mul]] at q
    unfold force
    linarith only [q]
  have hw : w.k (J s) = 0 := by rw [agree,hs,mul_zero]
  have r : HasDerivAt (fun t => w.force (J t)) (-B*e) s :=
    (w.inflection_force_rate hw).comp s (de s)
  simp_rw [f] at r
  linarith only [r.unique ((z.inflection_force_rate hs).const_mul c)]

/-- A line reflection multiplies signed curvature by the negative of
the arclength direction. A profile with nonzero rotation and an
inflection therefore has no such arclength symmetry. -/
theorem no_mirror_at_inflection {s : ℝ} (hs : z.k s = 0) (hb : b ≠ 0)
    {J : ℝ → ℝ} {e : ℝ} (de : ∀ t, HasDerivAt J e t) (unit : e^2 = 1)
    (mirror : ∀ t, z.k (J t) = -e*z.k t) : False := by
  have u := z.angular_comparison z hs de unit (by rw [neg_sq,unit]) mirror
  have ep : e ≠ 0 := by intro h; simp [h] at unit
  exact mul_ne_zero hb ep (show b*e=0 by linarith only [u])

end ClosedSimilarity.PeriodicSupportProfile
#print axioms ClosedSimilarity.PeriodicSupportProfile.no_mirror_at_inflection
