import LengthGrowth.ActualFlow.RotatingImplicit

/-! Two independent constraints in the reflection construction.
The bounds allow a common translation of the second response row. -/
noncomputable section
namespace LengthGrowth.RotatingFront

variable {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- After correction of the localized modes, the determinant stays
positive. The first row measures angle. The second separates the two
bumps, up to a common offset. -/
theorem two_mode_det {a b c d t : ℝ}
    (ha : |a-1| ≤ 1/8) (hb : |b-1| ≤ 1/8)
    (hc : |c| ≤ 3) (hd : |d| ≤ 3)
    (hc' : c ≤ t-5/8) (hd' : t+5/8 ≤ d) :
    1/2 ≤ a*d - b*c := by
  have e := mul_le_mul ha hd (abs_nonneg _) (by norm_num)
  have f := mul_le_mul hb hc (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at e f
  linarith only [(abs_le.mp e).1,(abs_le.mp f).2,hc',hd']

/-- The correction is computed from the PDE residual and the operator
norms, with simultaneous control of both scalar constraints. -/
theorem projected_mode (A : X →L[ℝ] Y) (R : Y →L[ℝ] X)
    (H : X →L[ℝ] (ℝ × ℝ)) (v : X) (right : ∀ f, A (R f) = f) :
    A (v - R (A v)) = 0 ∧
      ‖H (v - R (A v)) - H v‖ ≤ ‖H‖ * (‖R‖ * ‖A v‖) ∧
      ‖v - R (A v)‖ ≤ ‖v‖ + ‖R‖ * ‖A v‖ := by
  refine ⟨by rw [map_sub, right, sub_self], ?_,
    (norm_sub_le _ _).trans (add_le_add le_rfl (R.le_opNorm _))⟩
  rw [map_sub, sub_right_comm, sub_self, zero_sub, norm_neg]
  exact (H.le_opNorm _).trans (mul_le_mul_of_nonneg_left (R.le_opNorm _) (norm_nonneg _))

private theorem cofactors {a b : ℝ} (ha : |a| ≤ 3) (hb : |b| ≤ 3)
    (p : ℝ × ℝ) :
    ‖a * p.1 - b * p.2‖ ≤ 6 * ‖p‖ := by
  apply (norm_sub_le _ _).trans
  rw [norm_mul,norm_mul,Real.norm_eq_abs a,Real.norm_eq_abs b]
  calc
    _ ≤ 3 * ‖p‖ + 3 * ‖p‖ := add_le_add
      (mul_le_mul ha (norm_fst_le p) (norm_nonneg _) (by norm_num))
      (mul_le_mul hb (norm_snd_le p) (norm_nonneg _) (by norm_num))
    _ = _ := by ring

/-- Invert the two-dimensional response on the span of homogeneous modes. -/
theorem response_inverse (A : X →L[ℝ] Y) (H : X →L[ℝ] (ℝ × ℝ))
    (u v : X) (hu : A u = 0) (hv : A v = 0)
    (bu : ‖H u‖ ≤ 3) (bv : ‖H v‖ ≤ 3)
    (det : 1/2 ≤ (H u).1 * (H v).2 - (H v).1 * (H u).2) :
    ∃ B : (ℝ × ℝ) →L[ℝ] X,
      (∀ p, A (B p) = 0 ∧ H (B p) = p) ∧ ‖B‖ ≤ 12 * (‖u‖ + ‖v‖) := by
  let t := (H u).1 * (H v).2 - (H v).1 * (H u).2
  let fst := ContinuousLinearMap.fst ℝ ℝ ℝ
  let snd := ContinuousLinearMap.snd ℝ ℝ ℝ
  let a := (H v).2 • fst - (H v).1 • snd
  let b := (H u).1 • snd - (H u).2 • fst
  let B := t⁻¹ • (a.smulRight u + b.smulRight v)
  have form (p : ℝ × ℝ) :
      B p = t⁻¹ • (((H v).2 * p.1 - (H v).1 * p.2) • u +
        ((H u).1 * p.2 - (H u).2 * p.1) • v) := rfl
  have pt : 0 < t := lt_of_lt_of_le (by norm_num) det
  refine ⟨B, ?_, B.opNorm_le_bound (by positivity) ?_⟩
  · intro p
    rw [form, map_smul, map_add, map_smul, map_smul, hu, hv, smul_zero, smul_zero,
        add_zero, smul_zero, map_smul, map_add, map_smul, map_smul]
    refine ⟨rfl, ?_⟩
    apply Prod.ext
    all_goals
      simp only [Prod.smul_fst,Prod.smul_snd,Prod.fst_add,Prod.snd_add,smul_eq_mul]
      field_simp
      unfold t
      ring
  intro p
  have hi : ‖t⁻¹‖ ≤ 2 := by
    rw [norm_inv,Real.norm_of_nonneg pt.le,inv_le_iff_one_le_mul₀ pt]
    change 1/2 ≤ t at det
    linarith
  rw [norm_prod_le_iff, Real.norm_eq_abs, Real.norm_eq_abs] at bu bv
  have ca := cofactors bv.2 bv.1 p
  have cb := cofactors bu.1 bu.2 (p.2,p.1)
  rw [Prod.norm_def] at cb
  simp only [max_comm ‖p.2‖ ‖p.1‖, ← Prod.norm_def] at cb
  rw [form, norm_smul]
  apply le_trans (mul_le_mul hi (norm_add_le _ _) (norm_nonneg _) (by norm_num))
  rw [norm_smul,norm_smul]
  calc
    _ ≤ 2 * (6 * ‖p‖ * ‖u‖ + 6 * ‖p‖ * ‖v‖) := by gcongr
    _ = _ := by ring

/-- Apply the residual correction to one mode with known leading column. -/
private theorem column (A : X →L[ℝ] Y) (R : Y →L[ℝ] X)
    (H : X →L[ℝ] (ℝ × ℝ)) (right : ∀ f, A (R f) = f)
    (u : X) {m : ℝ} (hm : |m| ≤ 1)
    (err : ‖H u - (1,m)‖ + ‖H‖ * (‖R‖ * ‖A u‖) ≤ 1/8) :
    ∃ v, A v = 0 ∧ ‖v‖ ≤ ‖u‖ + ‖R‖ * ‖A u‖ ∧ ‖H v‖ ≤ 3 ∧
      |(H v).1 - 1| ≤ 1/8 ∧ |(H v).2 - m| ≤ 1/8 := by
  let v := u - R (A u)
  obtain ⟨h0,h1,h2⟩ := projected_mode A R H u right
  have h : ‖H v - (1,m)‖ ≤ 1/8 := by
    apply (norm_sub_le_norm_sub_add_norm_sub _ (H u) _).trans
    rw [add_comm]
    exact (add_le_add le_rfl h1).trans err
  have hn : ‖((1:ℝ),m)‖ ≤ 1 := norm_prod_le_iff.mpr ⟨by simp, by simpa using hm⟩
  have hv : ‖H v‖ ≤ 3 := by linarith only [h, hn, norm_sub_norm_le (H v) (1,m)]
  exact ⟨v,h0,h2,hv,by simpa using (norm_prod_le_iff.mp h).1,
    by simpa using (norm_prod_le_iff.mp h).2⟩

/-- Section 3 of AllTurning.md, equation (6). The uncorrected columns
approximate (1,m) and (1,n), as obtained from the two integrals of
negative cosine. The assumptions include the errors from the homogeneous
correction. The output has no dependence on the chosen turning number. -/
theorem two_mode_closure (A : X →L[ℝ] Y) (R : Y →L[ℝ] X)
    (H : X →L[ℝ] (ℝ × ℝ)) (right : ∀ f, A (R f) = f)
    (u v : X) {m n : ℝ} (hm : |m| ≤ 1) (hn : |n| ≤ 1)
    (neg : m ≤ -3/4) (pos : 3/4 ≤ n)
    (eu : ‖H u - (1,m)‖ + ‖H‖ * (‖R‖ * ‖A u‖) ≤ 1/8)
    (ev : ‖H v - (1,n)‖ + ‖H‖ * (‖R‖ * ‖A v‖) ≤ 1/8) :
    ∃ S : (Y × (ℝ × ℝ)) →L[ℝ] X,
      (∀ p, A (S p) = p.1 ∧ H (S p) = p.2) ∧
      ∀ f h, ‖S (f,h)‖ ≤ ‖R‖ * ‖f‖ +
        12 * ((‖u‖ + ‖R‖ * ‖A u‖) + (‖v‖ + ‖R‖ * ‖A v‖)) *
          (‖h‖ + ‖H‖ * (‖R‖ * ‖f‖)) := by
  obtain ⟨u',hu,bu,cu,au,du⟩ := column A R H right u hm eu
  obtain ⟨v',hv,bv,cv,av,dv⟩ := column A R H right v hn ev
  have a : |(H u').2| ≤ 3 := by simpa using (norm_snd_le _).trans cu
  have b : |(H v').2| ≤ 3 := by simpa using (norm_snd_le _).trans cv
  have det := two_mode_det (t:=0) au av a b
    (by linarith only [neg, (abs_le.mp du).2]) (by linarith only [pos, (abs_le.mp dv).1])
  obtain ⟨B,hB,bB⟩ := response_inverse A H u' v' hu hv cu cv det
  let P := R.comp (ContinuousLinearMap.fst ℝ Y (ℝ × ℝ))
  let S := P + B.comp (ContinuousLinearMap.snd ℝ Y (ℝ × ℝ) - H.comp P)
  have form (p : Y × (ℝ × ℝ)) : S p = R p.1 + B (p.2 - H (R p.1)) := rfl
  refine ⟨S, ?_, ?_⟩
  · intro p
    rw [form,map_add,map_add,right,(hB _).1,(hB _).2,add_zero,add_sub_cancel]
    exact ⟨rfl,rfl⟩
  intro f h
  rw [form]
  apply (norm_add_le _ _).trans
  apply add_le_add (R.le_opNorm _)
  apply (B.le_opNorm _).trans
  have bh := (H.le_opNorm (R f)).trans
    (mul_le_mul_of_nonneg_left (R.le_opNorm _) (norm_nonneg _))
  exact mul_le_mul (bB.trans (by gcongr))
    ((norm_sub_le _ _).trans (add_le_add le_rfl bh)) (norm_nonneg _) (by positivity)

end LengthGrowth.RotatingFront

#print axioms LengthGrowth.RotatingFront.two_mode_closure
