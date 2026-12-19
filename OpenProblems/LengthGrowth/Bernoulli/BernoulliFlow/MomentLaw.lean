import BernoulliFlow.MomentGradient

/-! # The exact physical-time law for the scale-invariant moment -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
open LengthGrowth LengthGrowth.ActualFlow
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace BernoulliFlow


open OneTurnFlow

variable (p : ClosedFrenetCurve)

theorem entropy_pos : 0 < entropy p :=
  mul_pos (pow_pos (bending_pos p) _) (moment_pos p)

theorem entropy_lower : (p.energy*p.period)^2 ≤ 2*entropy p := by
  have b := mul_le_mul_of_nonneg_left (moment_lower p) (sq_nonneg p.energy)
  unfold entropy
  linarith only [b]

theorem stationary {a : ℝ} (h : ∀ x,p.force x= -a*P p x) : loss p=0 := by
  have e (x : ℝ) : p.force x*J p x= -a*(J p x*P p x) := by rw [h];ring
  unfold loss
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul,dilations,mul_zero]

theorem adapted {a : ℝ} (h : ∀ x,p.force x= -a*P p x) (g : ∀ x,G p x=0) :
    coeff p=a/5 ∧ ∀ x,J p x=0 := by
  have w (x : ℝ) : W p x= -5*P p x := by
    have b := g x
    unfold G at b
    unfold W;linarith only [b]
  have e (x : ℝ) : p.force x*P p x=a/5*(W p x*P p x) := by rw [h,w];ring
  have k := force_work p
  simp_rw [e] at k
  rw [intervalIntegral.integral_const_mul,inertia_work] at k
  have m : coeff p=a/5 := by
    apply mul_right_cancel₀ (show 3*inertia p≠0 from
      (mul_pos (by norm_num) (moment_pos p)).ne')
    rw [coeff_eq]
    linarith only [k]
  exact ⟨m,fun x => by rw [J,h,w,m];ring⟩

theorem rate_identity :
    -3*p.energy^2*inertia p*loss p=
    (3*p.energy^2*(-p.dissipation))*inertia p+p.energy^3*response p := by
  rw [loss_rate]
  linarith only [congrArg (fun z => p.energy^2*z*response p) (coeff_eq p)]

variable (c : ForwardImmersion) {t : ℝ}

theorem profile_E (ht : 0≤t) : (profile c t).energy=c.energy t := by
  rw [profile_eq c ht,PeriodicRegularPosition.closedFrenetCurve_energy];rfl

theorem profile_D (ht : 0≤t) : (profile c t).dissipation=c.dissipation t := by
  rw [profile_eq c ht,PeriodicRegularPosition.closedFrenetCurve_dissipation];rfl

theorem entropy_d (hf : c.IsNormalFEF) (ht : 0<t) :
    HasDerivAt (fun x => entropy (profile c x))
      (-3*(profile c t).energy^2*inertia (profile c t)*loss (profile c t)) t := by
  have e : HasDerivAt (fun x => (profile c x).energy) (-(profile c t).dissipation) t := by
    rw [profile_D c ht.le]
    apply (c.energy_hasDerivAt_normal hf ht).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds ht] with x hx using profile_E c hx.le
  rw [rate_identity]
  apply ((e.pow 3).mul (response_d c hf ht)).congr_deriv
  norm_num

theorem descent (hf : c.IsNormalFEF) (ht : 0<t) {b : ℝ} {z : ℝ → ℝ} (cz : Continuous z)
    (h : let p := profile c t
         coeff p^2/4*(∫ x in (0:ℝ)..p.period,(G p x-b*z x)^2) <
           coeff p*b*(∫ x in (0:ℝ)..p.period,J p x*z x)) :
    deriv (fun x => entropy (profile c x)) t < 0 := by
  rw [(entropy_d c hf ht).deriv]
  have a := bending_pos (profile c t)
  have m := moment_pos (profile c t)
  have i := (sub_pos.mpr h).trans_le (test_bound (profile c t) b cz)
  exact mul_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) (by positivity)) m) i

end BernoulliFlow

#print axioms BernoulliFlow.entropy_d
#print axioms BernoulliFlow.descent
#print axioms BernoulliFlow.adapted
