import LengthGrowth.ActualFlow.TwoEndGrowth

noncomputable section
open Set MeasureTheory Filter Topology
namespace LengthGrowth.RotatingFront.Tail

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def R : ℝ := 1/10^13
def B : ℝ := 2/10^10

theorem R_pos : 0 < R := by norm_num [R]
theorem B_pos : 0 < B := by norm_num [B]

/-- Stable and unstable parts of the fundamental solution of the linear ODE. -/
structure LinearData (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  A : E →L[ℝ] E
  S : E →L[ℝ] E
  U : E →L[ℝ] E
  D : ℝ → E →L[ℝ] E
  split : ∀ v, S v + U v = v
  zero : ∀ v, D 0 v = v
  group : ∀ t s v, D t (D s v) = D (t+s) v
  deriv : ∀ t, HasDerivAt D (A.comp (D t)) t
  orth : ∀ s v, S (D s (U v)) = 0
  stable : ∀ t, 0 ≤ t → ∀ v, ‖D t (S v)‖ ≤ 400*Real.exp (-t/4)*‖v‖
  unstable : ∀ t, 0 ≤ t → ∀ v, ‖D (-t) (U v)‖ ≤ 400*Real.exp (-t/4)*‖v‖

/-- The nonlinearity after translating the circle using the actual parameter. -/
structure NonlinearData (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  g : E → ℝ → E
  cont : ∀ z, Continuous (fun v => g v z)
  size : ∀ x z, ‖x‖ ≤ B → |z| ≤ R → ‖g x z‖ ≤ (2*B+R)*‖x‖
  lip : ∀ x y z w, ‖x‖ ≤ B → ‖y‖ ≤ B → |z| ≤ R → |w| ≤ R →
    ‖g x z-g y w‖ ≤ (5*B+R)*‖x-y‖ + ‖y‖*|z-w|

def Decays (f : ℝ → E) (M : ℝ) : Prop :=
  ∀ t, 0 ≤ t → ‖f t‖ ≤ M*Real.exp (-t/8)

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem decay_coeff_nonneg {f : ℝ → E} {M : ℝ} (h : Decays f M) : 0 ≤ M := by
  simpa using (norm_nonneg (f 0)).trans (h 0 le_rfl)

namespace LinearData
variable (d : LinearData E)

omit [CompleteSpace E] in
theorem contD : Continuous d.D := continuous_iff_continuousAt.mpr
  fun t => (d.deriv t).continuousAt

def past (f : ℝ → E) (s : ℝ) := d.D (-s) (d.S (f s))
def future (f : ℝ → E) (s : ℝ) := d.D (-s) (d.U (f s))

omit [CompleteSpace E] in
theorem past_cont {f : ℝ → E} (hf : Continuous f) : Continuous (d.past f) :=
  (d.contD.comp continuous_neg).clm_apply (d.S.continuous.comp hf)

omit [CompleteSpace E] in
theorem future_cont {f : ℝ → E} (hf : Continuous f) : Continuous (d.future f) :=
  (d.contD.comp continuous_neg).clm_apply (d.U.continuous.comp hf)

/-- A fundamental solution with a constant chosen to cancel the growing modes. -/
def corr (f : ℝ → E) := -(∫ s in Ioi (0:ℝ), d.future f s)
def response (x : E) (f : ℝ → E) (t : ℝ) :=
  d.D t (d.S x + d.corr f + ∫ s in (0:ℝ)..t, d.D (-s) (f s))

omit [CompleteSpace E] in
theorem initial (x : E) (f : ℝ → E) :
    d.response x f 0 = d.S x + d.corr f := by
  simp [response, d.zero]

theorem response_deriv (x : E) {f : ℝ → E} (hf : Continuous f) (t : ℝ) :
    HasDerivAt (d.response x f) (d.A (d.response x f t) + f t) t := by
  have c : Continuous (fun s => d.D (-s) (f s)) :=
    (d.contD.comp continuous_neg).clm_apply hf
  have h := intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable 0 t)
    c.stronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt
  apply ((d.deriv t).clm_apply (h.const_add (d.S x + d.corr f))).congr_deriv
  simp [ContinuousLinearMap.comp_apply, d.group, d.zero, response]

theorem response_cont (x : E) {f : ℝ → E} (hf : Continuous f) :
    Continuous (d.response x f) :=
  continuous_iff_continuousAt.mpr fun t => (d.response_deriv x hf t).continuousAt

omit [CompleteSpace E] in
theorem future_int {f : ℝ → E} {M : ℝ} (hf : Continuous f) (hm : Decays f M) :
    IntegrableOn (d.future f) (Ioi 0) := by
  have h := (integrableOn_exp_mul_Ioi (show (-1/4:ℝ)<0 by norm_num) 0).const_mul (400*M)
  refine h.mono' (d.future_cont hf).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
  have ht' : 0 ≤ t := le_of_lt ht
  have u : ‖f t‖ ≤ M := (hm t ht').trans (mul_le_of_le_one_right
    (decay_coeff_nonneg hm) (Real.exp_le_one_iff.mpr (by linarith)))
  exact (d.unstable t ht' (f t)).trans (by
    apply (mul_le_mul_of_nonneg_left u (by positivity : 0 ≤ 400*Real.exp (-t/4))).trans
    rw [show -t/4 = -1/4*t by ring]
    exact le_of_eq (by ring))

theorem corr_orth {f : ℝ → E} {M : ℝ} (hf : Continuous f) (hm : Decays f M) :
    d.S (d.corr f) = 0 := by
  unfold corr
  rw [map_neg, ← d.S.integral_comp_comm (d.future_int hf hm)]
  simp [future,d.orth]

theorem future_bound {f : ℝ → E} {M : ℝ} (hf : Continuous f) (hm : Decays f M)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖d.D t (∫ s in Ioi t, d.future f s)‖ ≤ 1600*M*Real.exp (-t/8) := by
  have hi := (d.future_int hf hm).mono_set (Ioi_subset_Ioi ht)
  rw [← (d.D t).integral_comp_comm hi]
  let C := 400*M*Real.exp (-t/8)*Real.exp (t/4)
  have hg := (integrableOn_exp_mul_Ioi (show (-1/4:ℝ)<0 by norm_num) t).const_mul C
  have hM := decay_coeff_nonneg hm
  apply le_trans (norm_integral_le_of_norm_le hg ?_)
  · rw [integral_const_mul, integral_exp_mul_Ioi (by norm_num)]
    dsimp [C]
    rw [show -1/4*t = -(t/4) by ring, Real.exp_neg]
    have h := (Real.exp_pos (t/4)).ne'
    field_simp
    exact le_of_eq (by ring)
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with s hs
  have hts : t < s := hs
  unfold future
  rw [d.group,show t + -s = -(s-t) by ring]
  apply (d.unstable (s-t) (sub_nonneg.mpr hts.le) (f s)).trans
  have hs' : ‖f s‖ ≤ M*Real.exp (-t/8) :=
    (hm s (ht.trans hts.le)).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith)) hM)
  apply (mul_le_mul_of_nonneg_left hs' (by positivity : 0 ≤ 400*Real.exp (-(s-t)/4))).trans
  dsimp [C]
  rw [show -(s-t)/4 = t/4 + (-1/4)*s by ring, Real.exp_add]
  exact le_of_eq (by ring)

theorem corr_bound {f : ℝ → E} {M : ℝ} (hf : Continuous f) (hm : Decays f M) :
    ‖d.corr f‖ ≤ 1600*M := by
  simpa [corr, d.zero] using d.future_bound hf hm (t := 0) le_rfl

theorem past_bound {f : ℝ → E} {M : ℝ} (hf : Continuous f) (hm : Decays f M)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖d.D t (∫ s in (0:ℝ)..t, d.past f s)‖ ≤ 3200*M*Real.exp (-t/8) := by
  rw [← (d.D t).intervalIntegral_comp_comm ((d.past_cont hf).intervalIntegrable 0 t)]
  let C := 400*M*Real.exp (-t/4)
  have hM := decay_coeff_nonneg hm
  have cg : Continuous (fun s : ℝ => C*Real.exp (s/8)) := by fun_prop
  apply le_trans (intervalIntegral.norm_integral_le_of_norm_le ht ?_
    (cg.intervalIntegrable 0 t))
  · have hder (s : ℝ) : HasDerivAt (fun z : ℝ => 8*C*Real.exp (z/8)) (C*Real.exp (s/8)) s := by
      apply ((((hasDerivAt_id' s).div_const 8).exp).const_mul (8*C)).congr_deriv
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (f := fun z : ℝ => 8*C*Real.exp (z/8)) ht
      (fun s _ => (hder s).continuousAt.continuousWithinAt)
      (fun s _ => hder s) (cg.intervalIntegrable ..)]
    dsimp [C]
    apply (sub_le_self _ (by positivity)).trans
    rw [show -t/8 = -t/4 + t/8 by ring,Real.exp_add]
    exact le_of_eq (by ring)
  filter_upwards with s hs
  unfold past
  rw [d.group]
  apply (d.stable (t + -s) (by linarith [hs.2]) (f s)).trans
  apply (mul_le_mul_of_nonneg_left (hm s hs.1.le)
    (by positivity : 0 ≤ 400*Real.exp (-(t + -s)/4))).trans
  dsimp [C]
  rw [show -(t + -s)/4 = -t/4 + s/8 + s/8 by ring,
      Real.exp_add, Real.exp_add, show -s/8 = -(s/8) by ring, Real.exp_neg (s/8)]
  have hs' := (Real.exp_pos (s/8)).ne'
  field_simp
  exact le_of_eq (by ring)

omit [CompleteSpace E] in
theorem split_response (x : E) {f : ℝ → E} {M : ℝ} (hf : Continuous f)
    (hm : Decays f M) {t : ℝ} (ht : 0 ≤ t) :
    d.response x f t = d.D t (d.S x) + d.D t (∫ s in (0:ℝ)..t, d.past f s) -
        d.D t (∫ s in Ioi t, d.future f s) := by
  have hi := d.future_int hf hm
  have ds : Disjoint (Ioc 0 t) (Ioi t) :=
    disjoint_left.mpr (fun _ h h' => not_lt_of_ge h.2 h')
  have hfut := setIntegral_union ds measurableSet_Ioi (hi.mono_set Ioc_subset_Ioi_self)
    (hi.mono_set (Ioi_subset_Ioi ht))
  rw [Ioc_union_Ioi_eq_Ioi ht, ← intervalIntegral.integral_of_le ht] at hfut
  have hb : (fun s : ℝ => d.D (-s) (f s)) = (fun s => d.past f s + d.future f s) := by
    ext s
    rw [past, future, ← map_add, d.split]
  unfold response corr
  rw [hfut, hb, intervalIntegral.integral_add ((d.past_cont hf).intervalIntegrable ..)
      ((d.future_cont hf).intervalIntegrable ..)]
  simp only [map_add,map_neg]
  abel

theorem response_bound (x : E) {f : ℝ → E} {M : ℝ} (hf : Continuous f)
    (hm : Decays f M) : Decays (d.response x f) (400*‖x‖+4800*M) := by
  intro t ht
  rw [d.split_response x hf hm ht]
  apply (norm_sub_le _ _).trans
  apply (add_le_add (norm_add_le _ _) (d.future_bound hf hm ht)).trans
  have hs : ‖d.D t (d.S x)‖ ≤ 400*Real.exp (-t/8)*‖x‖ := by
    apply (d.stable t ht x).trans
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)) (norm_nonneg _)
  linarith only [hs, d.past_bound hf hm ht]

omit [CompleteSpace E] in
theorem corr_sub {f g : ℝ → E} {M N : ℝ} (hf : Continuous f) (hg : Continuous g)
    (hm : Decays f M) (hn : Decays g N) :
    d.corr (f-g) = d.corr f-d.corr g := by
  unfold corr
  have h (s : ℝ) : d.future (f-g) s = d.future f s - d.future g s := by
    simp [future]
  simp only [h,integral_sub (d.future_int hf hm) (d.future_int hg hn)]
  abel

omit [CompleteSpace E] in
theorem response_sub (x y : E) {f g : ℝ → E} {M N : ℝ} (hf : Continuous f)
    (hg : Continuous g) (hm : Decays f M) (hn : Decays g N) :
    d.response (x-y) (f-g) = d.response x f - d.response y g := by
  funext t
  have cf : Continuous (fun s => d.D (-s) (f s)) :=
    (d.contD.comp continuous_neg).clm_apply hf
  have cg : Continuous (fun s => d.D (-s) (g s)) :=
    (d.contD.comp continuous_neg).clm_apply hg
  simp only [response,Pi.sub_apply,d.corr_sub hf hg hm hn,map_sub,
    intervalIntegral.integral_sub (cf.intervalIntegrable 0 t) (cg.intervalIntegrable 0 t),map_add]
  abel

end LinearData
end LengthGrowth.RotatingFront.Tail
#print axioms LengthGrowth.RotatingFront.Tail.LinearData.response_deriv
#print axioms LengthGrowth.RotatingFront.Tail.LinearData.response_bound
#print axioms LengthGrowth.RotatingFront.Tail.LinearData.corr_bound
