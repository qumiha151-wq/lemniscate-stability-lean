import LengthGrowth.ActualFlow.ScaleSource

/-! The affine operator gap on classical slices is continuous in space and
additive in its argument. Neither fact requires positivity of the dilation. -/

noncomputable section
namespace LengthGrowth.RotatingFront.Rows.Join
open Quarter

set_option maxHeartbeats 750000

variable {u v : ℝ → ℝ}

private theorem far_op_cont (w : ℝ) (hv : ContDiff ℝ 4 v) : Continuous (farOperator w v) := by
  have d₁ : ContDiff ℝ 3 (deriv v) := hv.deriv'
  have d₂ : ContDiff ℝ 2 (deriv (deriv v)) := d₁.deriv'
  have d₃ : ContDiff ℝ 1 (deriv (deriv (deriv v))) := d₂.deriv'
  have c₄ := (contDiff_one_iff_deriv.mp d₃).2
  exact ((c₄.neg.sub (d₂.continuous.const_mul (5/2))).sub
    (hv.continuous.const_mul 2)).sub (d₁.continuous.const_mul w)

private theorem gap_linear_cont (a : Profile) (hG : Continuous (G a.k)) (hv : ContDiff ℝ 4 v) :
    Continuous (linearized a.k v) := by
  have ck := a.smooth.1.continuous
  have cp : Continuous (deriv a.k) := by rw [a.k_first]; exact a.smooth.2.1.continuous
  have cq : Continuous (deriv (deriv a.k)) := by
    rw [a.k_second]
    exact a.smooth.2.2.1.continuous.sub ((ck.pow 3).div_const 2)
  have d₁ : ContDiff ℝ 3 (deriv v) := hv.deriv'
  have d₂ : ContDiff ℝ 2 (deriv (deriv v)) := d₁.deriv'
  have d₃ : ContDiff ℝ 1 (deriv (deriv (deriv v))) := d₂.deriv'
  have c₄ := (contDiff_one_iff_deriv.mp d₃).2
  have hi : Continuous (fun s => ∫ r in (0:ℝ)..s, (deriv (deriv a.k) r + a.k r ^ 3) * v r) :=
    intervalIntegral.continuous_primitive (((cq.add (ck.pow 3)).mul hv.continuous).intervalIntegrable) 0
  have hV : Continuous (Quarter.variation a.k v) :=
    ((ck.neg.mul d₁.continuous).add (cp.mul hv.continuous)).sub (hi.const_mul 2)
  have c₀ : Continuous (fun s =>
      1/2 - 5 * a.k s * deriv (deriv a.k) s - 3 * deriv a.k s ^ 2 - 5/2 * a.k s ^ 4) :=
    ((continuous_const.sub ((ck.const_mul 5).mul cq)).sub
      ((cp.pow 2).const_mul 3)).sub ((ck.pow 4).const_mul (5/2))
  exact (((c₄.neg.sub (((ck.pow 2).const_mul (5/2)).mul d₂.continuous)).add
    ((hG.sub ((ck.const_mul 6).mul cp)).mul d₁.continuous)).add
    (c₀.mul hv.continuous)).add (hV.mul cp)

private theorem gap_cont_aux (a : Profile) (hG : Continuous (G a.k)) (L b : ℝ)
    (hv : ContDiff ℝ 4 v) : Continuous (scaleGap a L b v) := by
  have cf := far_op_cont a.w hv
  have cr : Continuous (referenceOp a L v) :=
    cf.add ((core_smooth L).continuous.mul ((gap_linear_cont a hG hv).sub cf))
  exact ((gap_linear_cont a hG (physical_smooth (stretch L b) hv)).comp
    (continuous_id'.const_mul (stretch L b))).sub cr

theorem scale_gap_cont {a : Profile} (h : Matching.Front a) (L b : ℝ) {v : ℝ → ℝ}
    (hv : ContDiff ℝ 4 v) : Continuous (scaleGap a L b v) := by
  refine gap_cont_aux a ?_ L b hv
  rw [h.G_formula]
  exact a.smooth.2.2.2.continuous

theorem scale_gap_cont_profile (a : Profile) (L b : ℝ) {v : ℝ → ℝ}
    (hv : ContDiff ℝ 4 v) : Continuous (scaleGap a L b v) := by
  have ck := a.smooth.1.continuous
  have cp : Continuous (deriv a.k) := by rw [a.k_first]; exact a.smooth.2.1.continuous
  have hc : Continuous (fun r => (deriv a.k r)^2 + (1 - (a.k r)^4) / 2) :=
    (cp.pow 2).add ((continuous_const.sub (ck.pow 4)).div_const 2)
  exact gap_cont_aux a ((ck.neg.mul cp).add
    (intervalIntegral.continuous_primitive hc.intervalIntegrable 0)) L b hv

theorem scale_gap_add (a : Profile) (L b : ℝ) {u v : ℝ → ℝ}
    (hu : ContDiff ℝ 4 u) (hv : ContDiff ℝ 4 v) :
    scaleGap a L b (u+v) = scaleGap a L b u + scaleGap a L b v := by
  funext x
  have fp : physical (stretch L b) (u+v) = physical (stretch L b) u + physical (stretch L b) v := rfl
  have ff : farOperator a.w (u+v) x = farOperator a.w u x + farOperator a.w v x := by
    obtain ⟨d₁, d₂, d₄⟩ := four_add hu hv
    unfold farOperator
    rw [d₄, d₂, d₁]
    simp only [Pi.add_apply]
    ring
  simp only [Pi.add_apply, scaleGap, referenceOp, fp, ff,
    linearized_add a hu hv, linearized_add a (physical_smooth (stretch L b) hu)
      (physical_smooth (stretch L b) hv)]
  ring

theorem scale_gap_sub (a : Profile) (L b : ℝ) {u v : ℝ → ℝ}
    (hu : ContDiff ℝ 4 u) (hv : ContDiff ℝ 4 v) :
    scaleGap a L b (u-v) = scaleGap a L b u - scaleGap a L b v := by
  apply eq_sub_iff_add_eq.mpr
  rw [← scale_gap_add a L b (u := u-v) (hu.sub hv) hv, sub_add_cancel]

#print axioms scale_gap_cont
#print axioms scale_gap_cont_profile
#print axioms scale_gap_add
#print axioms scale_gap_sub

end LengthGrowth.RotatingFront.Rows.Join
