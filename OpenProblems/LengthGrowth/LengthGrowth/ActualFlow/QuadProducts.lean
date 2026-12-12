import LengthGrowth.ActualFlow.QuadDrift

/-! Products with the integrated tangential velocity.  Taking differences
before estimating the factors incurs only one power of the arc length. -/

noncomputable section
open MeasureTheory Set
namespace LengthGrowth.RotatingFront.Rows.Join

set_option maxHeartbeats 850000

private theorem variation_change {D s ε : ℝ} {K u w : ℝ → ℝ}
    (hD : 0 < D) (hs : 0 ≤ s) (he : 0 ≤ ε)
    (hK : ContDiff ℝ 2 K) (hu : ContDiff ℝ 1 u) (hw : ContDiff ℝ 1 w)
    (h : ∀ x ∈ Icc (0:ℝ) s, |K x| ≤ D ∧ |deriv K x| ≤ D ∧ |deriv (deriv K) x| ≤ D)
    (hd : ∀ x ∈ Icc (0:ℝ) s, |u x - w x| ≤ ε ∧ |deriv u x - deriv w x| ≤ ε) :
    |Quarter.variation K u s - Quarter.variation K w s| ≤ 2*(D+D^3)*(1+s)*ε := by
  let f (x : ℝ) := deriv (deriv K) x + (K x)^3
  have hp : ContDiff ℝ 1 (deriv K) := hK.deriv'
  have cf : Continuous f := (hp.continuous_deriv le_rfl).add (hK.continuous.pow 3)
  have i : IntervalIntegrable (fun x => f x*u x) volume 0 s :=
    (cf.mul hu.continuous).intervalIntegrable 0 s
  have j : IntervalIntegrable (fun x => f x*w x) volume 0 s :=
    (cf.mul hw.continuous).intervalIntegrable 0 s
  have hi : |(∫ x in (0:ℝ)..s, f x*u x) - (∫ x in (0:ℝ)..s, f x*w x)| ≤
      ((D+D^3)*ε)*s := by
    rw [← intervalIntegral.integral_sub i j,← Real.norm_eq_abs]
    rw [show (D+D^3)*ε*s = (D+D^3)*ε*|s-0| by rw [sub_zero,abs_of_nonneg hs]]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    have hx' : x ∈ Icc 0 s := (uIcc_of_le hs) ▸ uIoc_subset_uIcc hx
    obtain ⟨k,_,q⟩ := h x hx'
    rw [Real.norm_eq_abs,← mul_sub,abs_mul]
    refine mul_le_mul ?_ (hd x hx').1 (abs_nonneg _) (by positivity)
    refine (abs_add_le _ _).trans (add_le_add q ?_)
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) k _
  obtain ⟨k,p,_⟩ := h s ⟨hs,le_rfl⟩
  obtain ⟨d₀,d₁⟩ := hd s ⟨hs,le_rfl⟩
  have iden : Quarter.variation K u s - Quarter.variation K w s =
      (-K s*(deriv u s - deriv w s) + deriv K s*(u s - w s)) -
      2*((∫ x in (0:ℝ)..s, f x*u x) - (∫ x in (0:ℝ)..s, f x*w x)) := by
    unfold Quarter.variation f
    ring
  rw [iden]
  refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  rw [abs_mul,abs_neg,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  refine (add_le_add (add_le_add (mul_le_mul k d₁ (abs_nonneg _) hD.le)
    (mul_le_mul p d₀ (abs_nonneg _) hD.le)) (mul_le_mul_of_nonneg_left hi (by norm_num))).trans ?_
  linarith [mul_nonneg (pow_nonneg hD.le 3) he]

private theorem drift_change {D : ℝ} (hD : 0 < D) :
    ∃ A : ℝ, 0 < A ∧ ∀ {s δ ε : ℝ} {K u w : ℝ → ℝ},
      0 ≤ s → 0 ≤ ε → δ ≤ 1 → ContDiff ℝ 2 K → ContDiff ℝ 1 u → ContDiff ℝ 1 w →
      (∀ x ∈ Icc (0:ℝ) s, |K x| ≤ D ∧ |deriv K x| ≤ D ∧ |deriv (deriv K) x| ≤ D) →
      (∀ x ∈ Icc (0:ℝ) s, |u x| ≤ δ ∧ |deriv u x| ≤ δ ∧ |w x| ≤ δ ∧ |deriv w x| ≤ δ) →
      (∀ x ∈ Icc (0:ℝ) s, |u x - w x| ≤ ε ∧ |deriv u x - deriv w x| ≤ ε) →
      |gNonlin K u s - gNonlin K w s| ≤ A*(1+s)*δ*ε := by
  obtain ⟨C,hC,hc⟩ := quad_drift_lip hD
  refine ⟨2*C,by positivity,?_⟩
  intro s δ ε K u w hs he hδ hK hu hw h hb hd
  have hn := (abs_nonneg _).trans (hb s ⟨hs,le_rfl⟩).1
  have hi : (∫ x in (0:ℝ)..s, |u x - w x| + |deriv u x - deriv w x|) ≤ (ε+ε)*s := by
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs,show (ε+ε)*s = (ε+ε)*|s-0| by rw [sub_zero,abs_of_nonneg hs]]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    have hx' : x ∈ Icc 0 s := (uIcc_of_le hs) ▸ uIoc_subset_uIcc hx
    rw [Real.norm_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))]
    exact add_le_add (hd x hx').1 (hd x hx').2
  refine (hc hs hδ (hK.of_le (by norm_num)) hu hw
    (fun x hx => ⟨(h x hx).1,hb x hx⟩)).trans ?_
  obtain ⟨p,q⟩ := hd s ⟨hs,le_rfl⟩
  exact (mul_le_mul_of_nonneg_left (add_le_add (add_le_add p q) hi) (by positivity)).trans_eq
    (by ring)

private theorem product_change {a b p q X Y U V : ℝ}
    (ha : |a-b| ≤ X) (hb : |b| ≤ Y) (hp : |p| ≤ U) (hq : |p-q| ≤ V) :
    |a*p - b*q| ≤ X*U + Y*V := by
  rw [show a*p-b*q = (a-b)*p+b*(p-q) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul ha hp (abs_nonneg _) ((abs_nonneg _).trans ha))
    (mul_le_mul hb hq (abs_nonneg _) ((abs_nonneg _).trans hb))

theorem quad_products {D : ℝ} (hD : 0 < D) :
    ∃ C : ℝ, 0 < C ∧ ∀ {s δ ε : ℝ} {K u w : ℝ → ℝ},
      0 ≤ s → 0 ≤ ε → δ ≤ 1 → ContDiff ℝ 2 K → ContDiff ℝ 1 u → ContDiff ℝ 1 w →
      (∀ x ∈ Icc (0:ℝ) s, |K x| ≤ D ∧ |deriv K x| ≤ D ∧ |deriv (deriv K) x| ≤ D) →
      (∀ x ∈ Icc (0:ℝ) s, |u x| ≤ δ ∧ |deriv u x| ≤ δ ∧ |w x| ≤ δ ∧ |deriv w x| ≤ δ) →
      (∀ x ∈ Icc (0:ℝ) s, |u x - w x| ≤ ε ∧ |deriv u x - deriv w x| ≤ ε) →
      |(Quarter.variation K u s * deriv u s + gNonlin K u s * (deriv K s + deriv u s)) -
        (Quarter.variation K w s * deriv w s + gNonlin K w s * (deriv K s + deriv w s))| ≤
        C * (1+s) * δ * ε := by
  obtain ⟨A,hA,ha⟩ := drift_change hD
  refine ⟨4*(D+D^3) + A*(D+2),by positivity,?_⟩
  intro s δ ε K u w hs he hδ hK hu hw h hb hd
  have h₀ : s ∈ Icc (0:ℝ) s := ⟨hs,le_rfl⟩
  have hn := (abs_nonneg _).trans (hb s h₀).1
  have hz : ContDiff ℝ 1 (fun _ : ℝ => (0:ℝ)) := contDiff_const
  have dz : ∀ x ∈ Icc (0:ℝ) s, |w x - 0| ≤ δ ∧
      |deriv w x - deriv (fun _ : ℝ => (0:ℝ)) x| ≤ δ :=
    fun x hx => by simpa only [deriv_const,sub_zero] using (hb x hx).2.2
  have vz := variation_change hD hs hn hK hw hz h dz
  have gz := ha hs hn hδ hK hw hz h (fun x hx =>
    ⟨(hb x hx).2.2.1,(hb x hx).2.2.2,by simpa using hn,by simpa using hn⟩) dz
  rw [show Quarter.variation K (fun _ => 0) s = 0 by simp [Quarter.variation],sub_zero] at vz
  rw [show gNonlin K (fun _ => 0) s = 0 by simp [gNonlin],sub_zero] at gz
  have g := gz.trans (mul_le_of_le_one_right (by positivity) hδ)
  have p := (hb s h₀).2.1
  have q := (hd s h₀).2
  have u₁ := (abs_add_le _ _).trans (add_le_add (h s h₀).2.1 (p.trans hδ))
  have u₂ : |(deriv K s + deriv u s) - (deriv K s + deriv w s)| ≤ ε := by
    rwa [add_sub_add_left_eq_sub]
  rw [add_sub_add_comm]
  refine (abs_add_le _ _).trans ?_
  exact (add_le_add (product_change (variation_change hD hs he hK hu hw h hd) vz p q)
    (product_change (ha hs he hδ hK hu hw h hb hd) g u₁ u₂)).trans_eq (by ring)

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.quad_products
