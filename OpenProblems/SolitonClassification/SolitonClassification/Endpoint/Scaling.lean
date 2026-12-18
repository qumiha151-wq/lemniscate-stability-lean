import SolitonClassification.Endpoint.Window

/-! # Orientation and dilation in the physical profile -/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
open Real
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Endpoint

/-- Choice of length unit and orientation. -/
structure Scale {d₀ P : ℝ} (z : PeriodicSupportProfile d₀ 0 P) (l r m σ : ℝ)
    : Prop extends Return z l r where
  pos : 0 < m
  rate : m^4=d₀
  unit : σ^2=1
  oriented_k : ∀ s ∈ Ioo l r,0 < σ*z.k s

namespace Return
variable {d₀ P l r : ℝ} {z : PeriodicSupportProfile d₀ 0 P} (h : Return z l r)
include h
theorem scale : ∃ m σ : ℝ,Scale z l r m σ := by
  obtain ⟨σ,e,k⟩ := h.choose_sign
  have p := z.dilation_pos h.period
  refine ⟨√(√d₀),σ,h,by positivity,?_,e,k⟩
  rw [show (√(√d₀))^4=((√(√d₀))^2)^2 by ring,
    sq_sqrt (sqrt_nonneg _),sq_sqrt p.le]
end Return

end ClosedSimilarity.Endpoint

namespace ClosedSimilarity.Endpoint

namespace Scale
variable {d₀ P l r m σ : ℝ} {z : PeriodicSupportProfile d₀ 0 P} (h : Scale z l r m σ)
include h

theorem interval {s : ℝ} (hs : s ∈ Ioo (l*m) (r*m)) : s/m ∈ Ioo l r :=
  ⟨(lt_div_iff₀ h.pos).mpr hs.1,(div_lt_iff₀ h.pos).mpr hs.2⟩

theorem deriv_k (s : ℝ) :
    HasDerivAt (fun y => σ*z.k (y/m)/m) (σ*z.v (s/m)/m^2) s := by
  apply ((((z.dk (s/m)).comp s ((hasDerivAt_id' s).div_const m)).const_mul σ).div_const m).congr_deriv
  have i := h.pos
  field_simp

theorem deriv_v (s : ℝ) :
    HasDerivAt (fun y => σ*z.v (y/m)/m^2)
      (-σ*m*z.p (s/m)-(σ*z.k (s/m)/m)^3/2) s := by
  apply ((((z.dv (s/m)).comp s ((hasDerivAt_id' s).div_const m)).const_mul σ).div_const
    (m^2)).congr_deriv
  have i := h.pos
  have t : σ^3=σ := by rw [pow_succ,h.unit,one_mul]
  field_simp
  linear_combination z.k (s/m)^3*t+2*σ*z.p (s/m)*h.rate

theorem deriv_w (s : ℝ) :
    HasDerivAt (fun y => -σ*m*z.p (y/m)) (σ*z.k (s/m)/m*(m*z.q (s/m))) s := by
  apply (((z.dp (s/m)).comp s ((hasDerivAt_id' s).div_const m)).const_mul (-σ*m)).congr_deriv
  have i := h.pos
  field_simp

theorem deriv_z (s : ℝ) :
    HasDerivAt (fun y => m*z.q (y/m)) (1-σ*z.k (s/m)/m*(-σ*m*z.p (s/m))) s := by
  apply (((z.dq (s/m)).comp s ((hasDerivAt_id' s).div_const m)).const_mul m).congr_deriv
  have i := h.pos
  field_simp
  linear_combination -(z.k (s/m)*z.p (s/m))*h.unit

end Scale

end ClosedSimilarity.Endpoint

namespace ClosedSimilarity.Endpoint

namespace Scale
variable {d₀ P l r m σ : ℝ} {z : PeriodicSupportProfile d₀ 0 P} (h : Scale z l r m σ)
include h

theorem normalized :
    ∃ C : Arc (3-4*((∫ s in l..r,|z.k s|)/π)^2/3)
        ((∫ s in l..r,|z.k s|)/π) (l*m) (r*m),
      C.k=fun y => σ*z.k (y/m)/m := by
  let θ (y : ℝ) := ∫ s in l..y,σ*z.k s
  have j : Continuous (fun s => σ*z.k s) := z.continuous_k.const_mul σ
  have d (y : ℝ) : HasDerivAt θ (σ*z.k y) y :=
    intervalIntegral.integral_hasDerivAt_right (j.intervalIntegrable _ _)
      (j.stronglyMeasurableAtFilter _ _) j.continuousAt
  have kl : θ l=0 := intervalIntegral.integral_same
  have kr : θ r=((∫ s in l..r,|z.k s|)/π)*π := by
    rw [div_mul_cancel₀ _ pi_pos.ne']
    exact h.toReturn.oriented h.unit h.oriented_k
  have p := h.pos.ne'
  refine ⟨⟨fun y => σ*z.k (y/m)/m,fun y => σ*z.v (y/m)/m^2,fun y => -σ*m*z.p (y/m),
      fun y => m*z.q (y/m),fun y => θ (y/m),h.win.band h.toReturn.turn_pos,
      mul_lt_mul_of_pos_right h.lr h.pos,h.deriv_k,h.deriv_v,h.deriv_w,h.deriv_z,?_,
      ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,rfl⟩
  · intro s
    apply ((d (s/m)).comp s ((hasDerivAt_id' s).div_const m)).congr_deriv
    ring
  · simp [mul_div_cancel_right₀ _ p,h.kl]
  · simp [mul_div_cancel_right₀ _ p,h.kr]
  · simp [mul_div_cancel_right₀ _ p,h.pl]
  · simp [mul_div_cancel_right₀ _ p,h.pr]
  · simp [mul_div_cancel_right₀ _ p,h.ql]
  · simp [mul_div_cancel_right₀ _ p,h.qr]
  · rwa [mul_div_cancel_right₀ _ p]
  · rwa [mul_div_cancel_right₀ _ p]
  · intro s hs
    exact (div_pos (h.oriented_k _ (h.interval hs)) h.pos).le
  intro s hs
  rw [←kr]
  exact h.toReturn.angle_inside h.oriented_k d kl _ (h.interval hs)

end Scale

end ClosedSimilarity.Endpoint

namespace ClosedSimilarity.Endpoint

namespace Return
variable {d₀ P l r : ℝ} {z : PeriodicSupportProfile d₀ 0 P} (h : Return z l r)
include h

theorem absolute_turn : (∫ s in l..r,|z.k s|)=3*π/2 := by
  obtain ⟨_,_,c⟩ := h.scale
  obtain ⟨C,_⟩ := c.normalized
  have i := C.frequency
  rw [div_eq_iff pi_pos.ne'] at i
  linarith

theorem exact_turn :
    ((∀ s ∈ Ioo l r,0 ≤ z.k s) ∧ (∫ s in l..r,z.k s) = 3*π/2) ∨
    ((∀ s ∈ Ioo l r,z.k s ≤ 0) ∧ (∫ s in l..r,z.k s) = -(3*π/2)) := by
  rcases h.sign with p|n
  · left
    refine ⟨fun s hs => (p s hs).le,?_⟩
    rw [←h.absolute_turn]
    apply intervalIntegral.integral_congr_uIoo
    rw [uIoo_of_lt h.lr]
    exact fun s hs => (abs_of_pos (p s hs)).symm
  right
  refine ⟨fun s hs => (n s hs).le,?_⟩
  rw [←h.absolute_turn,←intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr_uIoo
  rw [uIoo_of_lt h.lr]
  intro s hs
  simp only [abs_of_neg (n s hs),neg_neg]

theorem calibrated : z.v l^2=6*d₀/5 := by
  have u : z.force l=0 := by simp [PeriodicSupportProfile.force,h.pl]
  have v : z.force r=0 := by simp [PeriodicSupportProfile.force,h.pr]
  exact (z.either_exact_turn h.period h.lr h.kl h.kr u v h.exact_turn).2.2

end Return

end ClosedSimilarity.Endpoint

namespace ClosedSimilarity.Endpoint

namespace Return
variable {d₀ P l r : ℝ} {z : PeriodicSupportProfile d₀ 0 P} (h : Return z l r)
include h

theorem cubic (s : ℝ) : z.force s=5/18*z.k s^3 :=
  CenteredMarker.force_of_center_slope z h.kl h.pl h.ql h.calibrated s

theorem no_subperiod (t : ℝ) (p : 0 < t) (per : Function.Periodic z.k t) :
    2*(r-l) ≤ t := by
  by_contra! short
  have sym := (z.centered_inflection_reflection l h.kl h.pl h.ql (l-t/2)).1
  have eq := per (l-t/2)
  rw [show 2*l-(l-t/2)=l+t/2 by ring] at sym
  rw [show l-t/2+t=l+t/2 by ring] at eq
  exact h.nonzero _ (show l+t/2 ∈ Ioo l r from ⟨by linarith,by linarith⟩) (by linarith)

omit h in
theorem low (period : 0 < P) (kl : z.k l=0) (pl : z.p l=0) (ql : z.q l=0)
    (energy : P*(∫ s in (0:ℝ)..P,z.k s^2) ≤ 36*π) : Return z l (l+P/2) := by
  obtain ⟨kr,pr,qr⟩ := z.centered_half_marker kl pl ql
  have w := z.centered_turn_band period kl pl ql energy
  exact ⟨period,by linarith,kl,kr,pl,pr,ql,qr,
    window_of_band (lt_trans (by norm_num) w.1) w.2.2.2.1 w.2.2.2.2.2.1⟩

end Return

end ClosedSimilarity.Endpoint

#print axioms ClosedSimilarity.Endpoint.Return.scale
#print axioms ClosedSimilarity.Endpoint.Scale.deriv_k
#print axioms ClosedSimilarity.Endpoint.Scale.deriv_v
#print axioms ClosedSimilarity.Endpoint.Scale.deriv_w
#print axioms ClosedSimilarity.Endpoint.Scale.deriv_z
#print axioms ClosedSimilarity.Endpoint.Scale.normalized
#print axioms ClosedSimilarity.Endpoint.Return.absolute_turn
#print axioms ClosedSimilarity.Endpoint.Return.exact_turn
#print axioms ClosedSimilarity.Endpoint.Return.calibrated
#print axioms ClosedSimilarity.Endpoint.Return.cubic
#print axioms ClosedSimilarity.Endpoint.Return.no_subperiod
#print axioms ClosedSimilarity.Endpoint.Return.low
