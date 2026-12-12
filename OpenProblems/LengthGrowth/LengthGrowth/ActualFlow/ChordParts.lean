import LengthGrowth.ActualFlow.WavePrimitive

/-! Integration by parts using the two position coordinates. Neither the
reference curvature nor the perturbation has to be continuous. -/

noncomputable section
open MeasureTheory Set Filter Real
namespace LengthGrowth.RotatingFront.Rows.Join

set_option maxHeartbeats 750000

def chordCos (R : ℝ) (k : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ r in (0:ℝ)..x, cos (phase R k r)

def chordSin (R : ℝ) (k : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ r in (0:ℝ)..x, sin (phase R k r)

def chordTerm (R : ℝ) (k f : ℝ → ℝ) (x : ℝ) : ℝ :=
  chordCos R k x * (f x * sin (phase R f x)) +
  chordSin R k x * (f x * (cos (phase R f x) - 1))

variable {R : ℝ} {k f : ℝ → ℝ}

private theorem cos_phase_int (hk : IntervalIntegrable k volume 0 R) :
    IntervalIntegrable (fun x => cos (phase R k x)) volume 0 R :=
  (continuous_cos.comp_continuousOn (phase_continuous hk)).intervalIntegrable

private theorem sin_phase_int (hk : IntervalIntegrable k volume 0 R) :
    IntervalIntegrable (fun x => sin (phase R k x)) volume 0 R :=
  (continuous_sin.comp_continuousOn (phase_continuous hk)).intervalIntegrable

theorem chordCos_ac (hk : IntervalIntegrable k volume 0 R) :
    AbsolutelyContinuousOnInterval (chordCos R k) 0 R :=
  (cos_phase_int hk).absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc

theorem chordSin_ac (hk : IntervalIntegrable k volume 0 R) :
    AbsolutelyContinuousOnInterval (chordSin R k) 0 R :=
  (sin_phase_int hk).absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc

theorem chord_integrable (hk : IntervalIntegrable k volume 0 R)
    (hf : IntervalIntegrable f volume 0 R) :
    IntervalIntegrable (chordTerm R k f) volume 0 R := by
  have p := phase_continuous hf
  have cs : ContinuousOn (fun x => cos (phase R f x) - 1) (uIcc 0 R) :=
    (continuous_cos.comp_continuousOn p).sub continuousOn_const
  exact ((hf.mul_continuousOn (continuous_sin.comp_continuousOn p)).continuousOn_mul
    (chordCos_ac hk).continuousOn).add
    ((hf.mul_continuousOn cs).continuousOn_mul (chordSin_ac hk).continuousOn)

private def primitive (R : ℝ) (k f : ℝ → ℝ) (x : ℝ) : ℝ :=
  chordCos R k x * (cos (phase R f x) - 1) -
  chordSin R k x * (sin (phase R f x) - phase R f x)

private theorem primitive_ac (hk : IntervalIntegrable k volume 0 R)
    (hf : IntervalIntegrable f volume 0 R) :
    AbsolutelyContinuousOnInterval (primitive R k f) 0 R := by
  have b := phase_ac hf
  have u := ac_contraction b cos abs_cos_sub_cos_le
  have v := ac_contraction b sin abs_sin_sub_sin_le
  have c : AbsolutelyContinuousOnInterval (fun _ => (1:ℝ)) 0 R :=
    (contDiffOn_const).absolutelyContinuousOnInterval
  exact ((chordCos_ac hk).mul (u.sub c)).sub ((chordSin_ac hk).mul (v.sub b))

private theorem primitive_deriv (hk : IntervalIntegrable k volume 0 R)
    (hf : IntervalIntegrable f volume 0 R) :
    ∀ᵐ x : ℝ, x ∈ uIcc 0 R → HasDerivAt (primitive R k f)
      (cosError (phase R k x) (phase R f x) + chordTerm R k f x) x := by
  filter_upwards [(cos_phase_int hk).ae_hasDerivAt_integral,
    (sin_phase_int hk).ae_hasDerivAt_integral, phase_deriv_ae hf] with x hu hv hb
  intro h
  have a : HasDerivAt (chordCos R k) (cos (phase R k x)) x := hu h 0 left_mem_uIcc
  have b : HasDerivAt (chordSin R k) (sin (phase R k x)) x := hv h 0 left_mem_uIcc
  have d := hb h
  refine ((a.mul (d.cos.sub_const 1)).sub (b.mul (d.sin.sub d))).congr_deriv ?_
  simp only [Pi.sub_apply, cosError, cos_add, chordTerm]
  ring

theorem chord_integral {R : ℝ} (hR : 1 ≤ R) {k f : ℝ → ℝ}
    (hk : IntervalIntegrable k volume 0 R) (hf : IntervalIntegrable f volume 0 R) :
    remainder R k f = -(∫ x in (0:ℝ)..R, chordTerm R k f x) := by
  have hr : IntervalIntegrable (fun x => cosError (phase R k x) (phase R f x)) volume 0 R :=
    (cosError_cont (phase_continuous hk) (phase_continuous hf)).intervalIntegrable
  have e : (∫ x in (0:ℝ)..R, deriv (primitive R k f) x) =
      ∫ x in (0:ℝ)..R, cosError (phase R k x) (phase R f x) + chordTerm R k f x := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [primitive_deriv hk hf] with x hx
    intro h
    rw [uIoc_of_le (zero_le_one.trans hR)] at h
    have hi : x ∈ uIcc 0 R := by
      rw [uIcc_of_le (zero_le_one.trans hR)]
      exact Ioc_subset_Icc_self h
    exact (hx hi).deriv
  have h₀ : primitive R k f 0 = 0 := by simp [primitive, chordCos, chordSin]
  have h₁ : primitive R k f R = 0 := by simp [primitive, phase]
  rw [(primitive_ac hk hf).integral_deriv_eq_sub, h₁, h₀, sub_self,
    intervalIntegral.integral_add hr (chord_integrable hk hf)] at e
  exact eq_neg_of_add_eq_zero_left e.symm

#print axioms chordCos_ac
#print axioms chordSin_ac
#print axioms chord_integrable
#print axioms chord_integral

end LengthGrowth.RotatingFront.Rows.Join
