import LengthGrowth.ActualFlow.ShortEndpoint

noncomputable section
open Set MeasureTheory Filter Topology
namespace LengthGrowth.RotatingFront.Short
open Tail

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Fast (f : ℝ → E) (M : ℝ) : Prop :=
  ∀ t, 0 ≤ t → ‖f t‖ ≤ M*Real.exp (-t/5)

omit [NormedSpace ℝ E] in
theorem Fast.slow {f : ℝ → E} {M : ℝ} (h : Fast f M) : Decays f M := by
  have hp : 0 ≤ M := by simpa using (norm_nonneg (f 0)).trans (h 0 le_rfl)
  intro t ht
  exact (h t ht).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hp)

/-- The short shooting argument needs the sharper constant three in
the two real spectral planes. The rate on the stable plane must exceed
one fifth by at least one twelfth. -/
structure Sharp (d : LinearData E) : Prop where
  stable : ∀ t, 0 ≤ t → ∀ v, ‖d.D t (d.S v)‖ ≤ 3*Real.exp (-17*t/60)*‖v‖
  unstable : ∀ t, 0 ≤ t → ∀ v, ‖d.D (-t) (d.U v)‖ ≤ 3*Real.exp (-t/4)*‖v‖

namespace Sharp
variable [CompleteSpace E] {d : LinearData E} (c : Sharp d)
include c

theorem future_bound {f : ℝ → E} {M : ℝ} (hf : Continuous f) (hm : Fast f M)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖d.D t (∫ s in Ioi t, d.future f s)‖ ≤ 12*M*Real.exp (-t/5) := by
  have hi := (d.future_int hf hm.slow).mono_set (Ioi_subset_Ioi ht)
  rw [← (d.D t).integral_comp_comm hi]
  let C := 3*M*Real.exp (-t/5)*Real.exp (t/4)
  have hg := (integrableOn_exp_mul_Ioi (show (-1/4:ℝ)<0 by norm_num) t).const_mul C
  have hM := decay_coeff_nonneg hm.slow
  apply le_trans (norm_integral_le_of_norm_le hg ?_)
  · rw [integral_const_mul, integral_exp_mul_Ioi (by norm_num)]
    dsimp [C]
    rw [show -1/4*t = -(t/4) by ring, Real.exp_neg]
    have h := (Real.exp_pos (t/4)).ne'
    field_simp
    exact le_of_eq (by ring)
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with s hs
  have hts : t < s := hs
  unfold LinearData.future
  rw [d.group,show t + -s = -(s-t) by ring]
  apply (c.unstable (s-t) (sub_nonneg.mpr hts.le) (f s)).trans
  have hs' : ‖f s‖ ≤ M*Real.exp (-t/5) :=
    (hm s (ht.trans hts.le)).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith)) hM)
  apply (mul_le_mul_of_nonneg_left hs' (by positivity : 0 ≤ 3*Real.exp (-(s-t)/4))).trans
  dsimp [C]
  rw [show -(s-t)/4 = t/4 + (-1/4)*s by ring, Real.exp_add]
  exact le_of_eq (by ring)

theorem corr_bound {f : ℝ → E} {M : ℝ} (hf : Continuous f) (hm : Fast f M) :
    ‖d.corr f‖ ≤ 12*M := by
  simpa [LinearData.corr, d.zero] using c.future_bound hf hm (t := 0) le_rfl

theorem past_bound {f : ℝ → E} {M : ℝ} (hf : Continuous f) (hm : Fast f M)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖d.D t (∫ s in (0:ℝ)..t, d.past f s)‖ ≤ 36*M*Real.exp (-t/5) := by
  rw [← (d.D t).intervalIntegral_comp_comm ((d.past_cont hf).intervalIntegrable 0 t)]
  let C := 3*M*Real.exp (-17*t/60)
  have hM := decay_coeff_nonneg hm.slow
  have cg : Continuous (fun s : ℝ => C*Real.exp (s/12)) := by fun_prop
  apply le_trans (intervalIntegral.norm_integral_le_of_norm_le ht ?_
    (cg.intervalIntegrable 0 t))
  · have hder (s : ℝ) : HasDerivAt (fun z : ℝ => 12*C*Real.exp (z/12)) (C*Real.exp (s/12)) s := by
      apply ((((hasDerivAt_id' s).div_const 12).exp).const_mul (12*C)).congr_deriv
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (f := fun z : ℝ => 12*C*Real.exp (z/12)) ht
      (fun s _ => (hder s).continuousAt.continuousWithinAt)
      (fun s _ => hder s) (cg.intervalIntegrable ..)]
    dsimp [C]
    apply (sub_le_self _ (by positivity)).trans
    rw [show -t/5 = -17*t/60 + t/12 by ring,Real.exp_add]
    exact le_of_eq (by ring)
  filter_upwards with s hs
  unfold LinearData.past
  rw [d.group]
  apply (c.stable (t + -s) (by linarith [hs.2]) (f s)).trans
  apply (mul_le_mul_of_nonneg_left (hm s hs.1.le)
    (by positivity : 0 ≤ 3*Real.exp (-17*(t + -s)/60))).trans
  dsimp [C]
  rw [show -17*(t + -s)/60 = -17*t/60 + s/12 + s/5 by ring,
      Real.exp_add, Real.exp_add, show -s/5 = -(s/5) by ring, Real.exp_neg (s/5)]
  have hs' := (Real.exp_pos (s/5)).ne'
  field_simp
  exact le_of_eq (by ring)

theorem response_bound (x : E) {f : ℝ → E} {M : ℝ} (hf : Continuous f)
    (hm : Fast f M) : Fast (d.response x f) (3*‖x‖+48*M) := by
  intro t ht
  rw [d.split_response x hf hm.slow ht]
  apply (norm_sub_le _ _).trans
  apply (add_le_add (norm_add_le _ _) (c.future_bound hf hm ht)).trans
  have hs : ‖d.D t (d.S x)‖ ≤ 3*Real.exp (-t/5)*‖x‖ := by
    apply (c.stable t ht x).trans
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)) (norm_nonneg _)
  linarith only [hs, c.past_bound hf hm ht]

end Sharp
end LengthGrowth.RotatingFront.Short
#print axioms LengthGrowth.RotatingFront.Short.Sharp.response_bound
#print axioms LengthGrowth.RotatingFront.Short.Sharp.corr_bound
