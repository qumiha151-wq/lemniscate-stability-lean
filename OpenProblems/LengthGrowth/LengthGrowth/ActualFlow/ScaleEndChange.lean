import LengthGrowth.ActualFlow.ScaleDrift

/-! Stability of a truncated endpoint velocity under a change of length.
The two endpoint integrals may be compared on a common interval because the
curvatures are already flat.  Integration by parts avoids differentiating
the spatial jet with respect to the length. -/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ContDiff
namespace LengthGrowth.RotatingFront.Rows.Join

set_option maxHeartbeats 850000

theorem truncated_length_lip {a : Profile} (h : Matching.Front a) :
    ∃ M : ℝ, 0 < M ∧ ∀ {L b c : ℝ}, 2 ≤ L → |b| ≤ 1/2 → |c| ≤ 1/2 →
      ∀ x : ℝ, 0 ≤ x →
        |truncated a (L+b) x - truncated a (L+c) x| ≤
          M * Real.exp (-(3/256)*L) * |b-c| := by
  obtain ⟨M,hM,hm⟩ := truncated_rate_decay h
  refine ⟨M,hM,?_⟩
  intro L b c hL hb hc x hx
  have low : ∀ r ∈ Ici (3*L/4), 1 ≤ r := fun r hr =>
    le_trans (by linarith : 1 ≤ 3*L/4) hr
  have dm (r : ℝ) (hr : r ∈ Ici (3*L/4)) :
      ‖deriv (fun l => truncated a l x) r‖ ≤ M * Real.exp (-(3/256)*L) := by
    rw [(truncated_length_deriv a (low r hr) x).deriv,Real.norm_eq_abs]
    exact (hm r (low r hr) x hx).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith [show 3*L/4 ≤ r from hr])) hM.le)
  have e := (convex_Ici (3*L/4)).norm_image_sub_le_of_norm_deriv_le
    (fun r hr => (truncated_length_deriv a (low r hr) x).differentiableAt) dm
    (show L+c ∈ Ici (3*L/4) by rw [mem_Ici]; linarith [(abs_le.mp hc).1])
    (show L+b ∈ Ici (3*L/4) by rw [mem_Ici]; linarith [(abs_le.mp hb).1])
  simpa only [Real.norm_eq_abs,add_sub_add_left_eq_sub] using e

private def endDensity (u : ℝ → ℝ) (x : ℝ) :=
  (deriv u x)^2 + (1 - (u x)^4)/2

private theorem endDensity_cont {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) :
    Continuous (endDensity u) := by
  have h := hu.continuous
  have p := hu.continuous_deriv (by simp)
  unfold endDensity
  fun_prop

private theorem tail_flat (a : Profile) {r x : ℝ} (hr : 1 ≤ r) (hx : r ≤ x) :
    truncated a r x = 1 ∧ deriv (truncated a r) x = 0 := by
  have he : truncated a r =ᶠ[𝓝 x] fun _ => 1 := by
    filter_upwards [lt_mem_nhds (show r/5 < x by linarith)] with y hy
    rw [truncated,core_zero hr hy.le,zero_mul,add_zero]
  exact ⟨he.eq_of_nhds,by rw [he.deriv_eq,deriv_const]⟩

private theorem common_end (a : Profile) {r R : ℝ} (hr : 1 ≤ r) (hR : r ≤ R) :
    Quarter.G (truncated a r) r = ∫ x in (0:ℝ)..R, endDensity (truncated a r) x := by
  have hc := endDensity_cont (truncated_smooth a r)
  have he : (∫ x in r..R, endDensity (truncated a r) x) = 0 := by
    rw [← intervalIntegral.integral_zero (a := r) (b := R) (μ := volume)]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hR] at hx
    obtain ⟨hu,hp⟩ := tail_flat a hr hx.1
    simp [endDensity,hu,hp]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 r)
    (hc.intervalIntegrable r R),he,add_zero,Quarter.G,(tail_flat a hr le_rfl).2,mul_zero,zero_add]
  rfl

private theorem endDensity_identity {u v : ℝ → ℝ} {R : ℝ}
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (h0 : u 0 = v 0) (hR : u R = v R) :
    (∫ x in (0:ℝ)..R, endDensity u x) - (∫ x in (0:ℝ)..R, endDensity v x) =
      ∫ x in (0:ℝ)..R, (v x - u x) * (deriv (deriv u) x + deriv (deriv v) x) +
        ((v x)^4 - (u x)^4)/2 := by
  have d₁ (w : ℝ → ℝ) (hw : ContDiff ℝ ∞ w) : ContDiff ℝ 1 (deriv w) :=
    (show ContDiff ℝ 2 w from contDiff_infty.mp hw 2).deriv'
  have p := d₁ u hu
  have q := d₁ v hv
  have cu := hu.continuous
  have cv := hv.continuous
  have cp := p.continuous
  have cq := q.continuous
  have cp' := p.continuous_deriv le_rfl
  have cq' := q.continuous_deriv le_rfl
  let d (x : ℝ) := (deriv u x - deriv v x) * (deriv u x + deriv v x) +
    (u x - v x) * (deriv (deriv u) x + deriv (deriv v) x)
  have cd : Continuous d := by unfold d; fun_prop
  have hd (x : ℝ) : HasDerivAt (fun y => (u y - v y) * (deriv u y + deriv v y)) (d x) x :=
    (((hu.differentiable (by simp) x).hasDerivAt.sub
      (hv.differentiable (by simp) x).hasDerivAt).mul
      ((p.differentiable one_ne_zero x).hasDerivAt.add (q.differentiable one_ne_zero x).hasDerivAt))
  have he : (∫ x in (0:ℝ)..R, d x) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      (cd.intervalIntegrable 0 R),hR,h0,sub_self,sub_self,zero_mul,zero_mul,sub_self]
  have i := (endDensity_cont hu).intervalIntegrable 0 R (μ := volume)
  have j := (endDensity_cont hv).intervalIntegrable 0 R (μ := volume)
  have sub (r : ℝ) : r - (∫ x in (0:ℝ)..R, d x) = r := by rw [he,sub_zero]
  rw [← intervalIntegral.integral_sub i j,← sub (∫ x in (0:ℝ)..R, endDensity u x - endDensity v x),
    ← intervalIntegral.integral_sub (i.sub j) (cd.intervalIntegrable 0 R)]
  apply intervalIntegral.integral_congr
  intro x _
  unfold d endDensity
  ring

private theorem scalar_change {u v p q D ε : ℝ} (hu : |u| ≤ D)
    (hv : |v| ≤ D) (hp : |p| ≤ D) (hq : |q| ≤ D) (he : |v-u| ≤ ε) :
    |(v-u)*(p+q) + (v^4-u^4)/2| ≤ (2*D+2*D^3)*ε := by
  have hε := (abs_nonneg _).trans he
  have h₁ : |v^4-u^4| ≤ ε*4*D^3 := by
    have h := abs_pow_sub_pow_le v u 4
    norm_num at h
    exact h.trans (mul_le_mul (mul_le_mul_of_nonneg_right he (by norm_num))
      (pow_le_pow_left₀ (by positivity) (max_le hv hu) 3) (by positivity) (by positivity))
  have h₂ := mul_le_mul he ((abs_add_le p q).trans (add_le_add hp hq)) (abs_nonneg _) hε
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith

theorem truncated_speed_sharp {a : Profile} (h : Matching.Front a) :
    ∃ C : ℝ, 0 < C ∧ ∀ {L b c : ℝ}, 2 ≤ L → |b| ≤ 1/2 → |c| ≤ 1/2 →
      |Quarter.G (truncated a (L+b)) (L+b) - Quarter.G (truncated a (L+c)) (L+c)| ≤
        C * Real.exp (-(1/128)*L) * |b-c| := by
  obtain ⟨M,hM,hm⟩ := truncated_length_lip h
  obtain ⟨D,hD,hj⟩ := truncated_jet_compare h
  refine ⟨(2*D+2*D^3)*M*256,by positivity,?_⟩
  intro L b c hL hb hc
  have hl : 1 ≤ L+b := by linarith [(abs_le.mp hb).1]
  have hr : 1 ≤ L+c := by linarith [(abs_le.mp hc).1]
  have h₁ : L+b ≤ L+1 := by linarith [(abs_le.mp hb).2]
  have h₂ : L+c ≤ L+1 := by linarith [(abs_le.mp hc).2]
  have h₀ : truncated a (L+b) 0 = truncated a (L+c) 0 := by
    rw [truncated,truncated,core_one hl (by linarith),core_one hr (by linarith)]
  have he : truncated a (L+b) (L+1) = truncated a (L+c) (L+1) :=
    (tail_flat a hl h₁).1.trans (tail_flat a hr h₂).1.symm
  rw [common_end a hl h₁,common_end a hr h₂,
    endDensity_identity (truncated_smooth a _) (truncated_smooth a _) h₀ he,← Real.norm_eq_abs]
  let A := (2*D + 2*D^3) * (M * Real.exp (-(3/256)*L) * |b-c|)
  refine le_trans (b := A * |L+1-0|) ?_ ?_
  · apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    have ht := uIoc_subset_uIcc hx
    rw [uIcc_of_le (by linarith : 0 ≤ L+1)] at ht
    have hp := (hj _ hl 2 (by decide) _ ht.1).1
    have hq := (hj _ hr 2 (by decide) _ ht.1).1
    simp only [iteratedDeriv_succ,iteratedDeriv_zero] at hp hq
    rw [Real.norm_eq_abs]
    refine scalar_change (hj _ hl 0 (by decide) _ ht.1).1
      (hj _ hr 0 (by decide) _ ht.1).1 hp hq ?_
    rw [abs_sub_comm]
    exact hm hL hb hc x ht.1
  · have ha : 0 ≤ A := by unfold A; positivity
    rw [sub_zero,abs_of_nonneg (by linarith : 0 ≤ L+1)]
    have hs : L+1 ≤ 256*Real.exp (L/256) := by linarith [Real.add_one_le_exp (L/256)]
    refine (mul_le_mul_of_nonneg_left hs ha).trans_eq ?_
    have ep : Real.exp (-(1/128)*L) = Real.exp (-(3/256)*L) * Real.exp (L/256) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [ep]
    unfold A
    ring

theorem truncated_speed_lip {a : Profile} (h : Matching.Front a) :
    ∃ C : ℝ, 0 < C ∧ ∀ {L b c : ℝ}, 2 ≤ L → |b| ≤ 1/2 → |c| ≤ 1/2 →
      |Quarter.G (truncated a (L+b)) (L+b) - Quarter.G (truncated a (L+c)) (L+c)| ≤
        C * (1+L) * Real.exp (-(1/128)*L) * |b-c| := by
  obtain ⟨C,hC,hc⟩ := truncated_speed_sharp h
  refine ⟨C,hC,?_⟩
  intro L b c hL hb hd
  exact (hc hL hb hd).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC.le (by linarith))
    (Real.exp_pos _).le) (abs_nonneg _))

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.truncated_length_lip
#print axioms LengthGrowth.RotatingFront.Rows.Join.truncated_speed_sharp
#print axioms LengthGrowth.RotatingFront.Rows.Join.truncated_speed_lip
