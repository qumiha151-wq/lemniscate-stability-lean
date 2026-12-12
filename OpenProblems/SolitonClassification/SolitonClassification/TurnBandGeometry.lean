import SolitonClassification.TurnBandScalar

noncomputable section
open Set Real MeasureTheory
namespace ClosedSimilarity.PeriodicSupportProfile
open LowBending LowBending.ClosedFrenetCurve

/-- A monotone turning angle and the vanishing projection of the displacement
give the sharp elliptic action inequality directly on the arc. -/
private theorem arc_action {a b L l r σ t : ℝ} (z : PeriodicSupportProfile a b L)
    (lr : l < r) (pl : z.p l = 0) (ql : z.q l = 0) (pr : z.p r = 0) (qr : z.q r = 0)
    (sign : σ = 1 ∨ σ = -1) (positive : ∀ s ∈ Ioo l r, 0 < σ * z.k s)
    (turn : σ * (∫ s in l..r,z.k s) = 2*t) (upper : t < π) :
    16 * (zeroTurnAction t)^2 ≤ 4 * ((r-l) * (∫ s in l..r,z.k s ^ 2)) * (-cos t) := by
  let θ := fun s => ∫ u in l..s,z.k u
  have dt (s : ℝ) : HasDerivAt θ (z.k s) s := intervalIntegral.integral_hasDerivAt_right
    (z.continuous_k.intervalIntegrable l s) z.continuous_k.stronglyMeasurable.stronglyMeasurableAtFilter
    z.continuous_k.continuousAt
  let f := fun s => σ * θ s - t
  have df (s : ℝ) : HasDerivAt f (σ * z.k s) s := ((dt s).const_mul σ).sub_const t
  have cf := continuous_iff_continuousAt.mpr (fun s => (df s).continuousAt)
  have fl : f l = -t := by simp [f,θ]
  have fr : f r = t := by dsimp only [f,θ]; rw [turn]; ring
  have m : MonotoneOn f (Icc l r) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc l r) cf.continuousOn
      (fun s _ => (df s).differentiableAt.differentiableWithinAt)
    rw [interior_Icc]
    intro s hs
    rw [(df s).deriv]
    exact (positive s hs).le
  have valid (s : ℝ) (hs : s ∈ Icc l r) : 0 ≤ cos (f s) - cos t := by
    have lo := m (left_mem_Icc.mpr lr.le) hs hs.1
    have hi := m hs (right_mem_Icc.mpr lr.le) hs.2
    rw [fl] at lo
    rw [fr] at hi
    rw [←cos_abs]
    exact sub_nonneg.mpr (cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) upper.le
      (abs_le.mpr ⟨lo,hi⟩))
  let X := fun s => z.q s * cos (f s) - σ * z.p s * sin (f s)
  have dX (s : ℝ) : HasDerivAt X (cos (f s)) s := by
    apply (((z.dq s).mul (df s).cos).sub (((z.dp s).const_mul σ).mul (df s).sin)).congr_deriv
    rcases sign with rfl|rfl <;> ring
  have close : (∫ s in l..r,cos (f s)) = 0 := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s (_:s∈uIcc l r) => dX s)
      ((continuous_cos.comp cf).intervalIntegrable ..)
    simpa [X,pl,ql,pr,qr] using h
  let w := fun u => √(cos u - cos t)
  have cw : Continuous w := (continuous_cos.sub continuous_const).sqrt
  let H := fun u => ∫ y in (-t)..u,w y
  have dh (s : ℝ) : HasDerivAt H (w s) s :=
    intervalIntegral.integral_hasDerivAt_right (cw.intervalIntegrable ..)
      (cw.stronglyMeasurableAtFilter _ _) cw.continuousAt
  have even : (∫u in (-t)..0,w u)=zeroTurnAction t := by
    have h := intervalIntegral.integral_comp_neg (a:=0) (b:=t) w
    simpa only [neg_zero,w,cos_neg,zeroTurnAction] using h.symm
  have symm := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    (cw.intervalIntegrable (-t) 0) (cw.intervalIntegrable 0 t)
  rw [even] at symm
  change zeroTurnAction t + zeroTurnAction t = (∫ u in (-t)..t,w u) at symm
  have dhf (s : ℝ) : HasDerivAt (H ∘ f) (w (f s) * (σ*z.k s)) s := (dh _).comp s (df s)
  have cost : (∫ s in l..r, w (f s) * (σ*z.k s)) = 2 * zeroTurnAction t := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => dhf s)
      (((cw.comp cf).mul (z.continuous_k.const_mul σ)).intervalIntegrable ..)]
    simp only [Function.comp_apply,fr,fl,H,intervalIntegral.integral_same,sub_zero]
    linarith only [symm]
  have sqint : (∫s in l..r,(w (f s))^2) = (r-l)*(-cos t) := by
    unfold w
    rw [intervalIntegral.integral_congr (g:=fun s => cos (f s)-cos t)
      (fun s hs => sq_sqrt (valid s (by rwa [uIcc_of_le lr.le] at hs))),
      intervalIntegral.integral_sub (f:=fun s=>cos (f s)) (g:=fun _=>cos t)
        ((continuous_cos.comp cf).intervalIntegrable ..)
        intervalIntegrable_const,close,intervalIntegral.integral_const,smul_eq_mul]
    ring
  have cs := interval_integral_mul_sq_le (cw.comp cf) (z.continuous_k.const_mul σ) lr.le
  have sqsign : σ^2 = 1 := by rcases sign with rfl|rfl <;> norm_num
  simp only [Function.comp_apply,mul_pow,sqsign,one_mul] at cs
  rw [cost,sqint] at cs
  linarith only [cs]


theorem half_square_integral {a b L l : ℝ} (z : PeriodicSupportProfile a b L)
    (kl : z.k l = 0) (pl : z.p l = 0) (ql : z.q l = 0) :
    (∫ s in (0:ℝ)..L,z.k s ^ 2) = 2 * (∫ s in l..l+L/2,z.k s ^ 2) := by
  have sym (s : ℝ) := (z.centered_inflection_reflection l kl pl ql s).1
  have per : Function.Periodic (fun t => z.k t ^ 2) L := fun s => by simp only [z.periodic_k s]
  have shift := per.intervalIntegral_add_eq 0 (l-L/2)
  rw [zero_add,show l-L/2+L = l+L/2 by ring] at shift
  have same : (∫ s in l-L/2..l,z.k s ^ 2) = ∫ s in l..l+L/2,z.k s ^ 2 := by
    calc
      _ = ∫ s in l-L/2..l,z.k (2*l-s) ^ 2 := by simp_rw [sym,neg_sq]
      _ = _ := by rw [intervalIntegral.integral_comp_sub_left (f:=fun s => z.k s ^ 2),
        show 2*l-l = l by ring,show 2*l-(l-L/2) = l+L/2 by ring]
  have ck : Continuous (fun s => z.k s ^ 2) := z.continuous_k.pow 2
  have add := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    (ck.intervalIntegrable (l-L/2) l) (ck.intervalIntegrable l (l+L/2))
  linarith only [shift,add,same]

/-- Rational angle and frequency bounds at an arbitrary centered
inflection of a low-energy pure expander. Absolute curvature permits
either orientation of the chosen leaf. -/
theorem centered_turn_band {a L l : ℝ} (z : PeriodicSupportProfile a 0 L)
    (hL : 0 < L) (kl : z.k l = 0) (pl : z.p l = 0) (ql : z.q l = 0)
    (energy : L * (∫ s in (0:ℝ)..L,z.k s ^ 2) ≤ 36 * π) :
    let T := ∫ s in l..l+L/2,|z.k s|
    4.32 < T ∧ T < 4.85 ∧
    5/12 ≤ (π/T)^2 ∧ (π/T)^2 ≤ 53/100 ∧
    -(1/2) ≤ (T/π)^2 - 9/4 ∧ (T/π)^2 - 9/4 ≤ 3/20 ∧ 9/10 < |sin T| := by
  let r := l+L/2
  let T := ∫ s in l..r,|z.k s|
  have lr : l < r := by dsimp only [r]; linarith
  have ⟨kr,pr,qr⟩ := z.centered_half_marker kl pl ql
  have lower : π < T := z.centered_zero_cost hL lr kl pl ql kr
  have cap : 36*π < 16*π^2 := by nlinarith only [mul_pos pi_pos (sub_pos.mpr pi_gt_three),pi_pos]
  have side := z.centered_half_sign hL kl pl ql (energy.trans cap.le)
  have sign : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ s ∈ Ioo l r, 0 < σ*z.k s := by
    rcases side with hp|hn
    · exact ⟨1,Or.inl rfl,fun s h => by rw [one_mul]; exact hp s h⟩
    exact ⟨-1,Or.inr rfl,fun s h => by rw [neg_one_mul]; exact neg_pos.mpr (hn s h)⟩
  obtain ⟨σ,sign,pos⟩ := sign
  have turn : σ * (∫ s in l..r,z.k s) = T := by
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s hs
    change σ * z.k s = |z.k s|
    rw [uIcc_of_le lr.le] at hs
    rcases hs.1.eq_or_lt with h|h
    · rw [←h,kl,abs_zero,mul_zero]
    rcases hs.2.eq_or_lt with e|e
    · change z.k r = 0 at kr
      rw [e,kr,abs_zero,mul_zero]
    have absval : |σ * z.k s| = |z.k s| := by rcases sign with rfl|rfl <;> simp
    rw [abs_of_pos (pos s ⟨h,e⟩)] at absval
    exact absval
  have squared : 4 * ((r-l) * (∫ s in l..r,z.k s ^ 2)) ≤ 36 * π := by
    rw [z.half_square_integral kl pl ql] at energy
    dsimp only [r]
    linarith only [energy]
  have cs := interval_integral_mul_sq_le (f:=fun _ : ℝ => (1:ℝ))
    continuous_const z.continuous_k.abs lr.le
  have cs' : T ^ 2 ≤ (r-l) * (∫ s in l..r,z.k s ^ 2) := by simpa [T] using cs
  have range : T/2 < π := by
    by_contra! bad
    have sq := pow_le_pow_left₀ (show 0 ≤ 2*π by positivity) (show 2*π ≤ T by linarith) 2
    linarith only [sq,squared,cs',cap]
  have first : π/2 < T/2 := by linarith
  have action := z.arc_action lr pl ql pr qr sign pos (show σ * (∫ s in l..r,z.k s) = 2 * (T/2)
    by rw [turn];ring) range
  have neg := cos_neg_of_pi_div_two_lt_of_lt first (by linarith [pi_pos])
  have upper := action.trans (mul_le_mul_of_nonneg_right squared (neg_nonneg.mpr neg.le))
  obtain ⟨lo,hi⟩ := TurnBand.angle_band first range upper
  rw [show 2*(T/2)=T by ring] at lo hi
  exact ⟨lo,hi,TurnBand.frequency_band lo hi⟩

end ClosedSimilarity.PeriodicSupportProfile
#print axioms ClosedSimilarity.PeriodicSupportProfile.centered_turn_band
