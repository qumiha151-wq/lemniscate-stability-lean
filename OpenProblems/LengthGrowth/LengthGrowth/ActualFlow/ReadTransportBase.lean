import LengthGrowth.ActualFlow.ReadBudget

/-! Sharp addition of majorants by the L² triangle inequality, and
multiplication by a spatial field bounded on the moving intervals. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join.sourceBudget

set_option maxHeartbeats 750000

variable {R w η A B : ℝ} {f g : ℝ → ℝ → ℝ}

private theorem squared (u : Lp ℝ 2 half) : ‖u‖^2 = ∫ t, (u t)^2 ∂half := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

private theorem root (h : sourceBudget R w η f A) (ha : 0 ≤ A) :
    ∃ u : Lp ℝ 2 half, ‖u‖ ≤ A ∧
      ∀ᵐ t ∂half, Real.exp (η*t)*endNorm (lengthAt R w t) (f t) ≤ u t := by
  obtain ⟨H,hi,hb,he⟩ := h
  have ht : (fun t => (Real.sqrt (H t))^2) =ᵐ[half] H :=
    he.mono fun _ hh => Real.sq_sqrt ((sq_nonneg _).trans hh)
  have hm : MemLp (fun t => Real.sqrt (H t)) 2 half :=
    (memLp_two_iff_integrable_sq
      (Real.continuous_sqrt.comp_aestronglyMeasurable hi.aestronglyMeasurable)).mpr
      (hi.congr ht.symm)
  refine ⟨hm.toLp _,?_,?_⟩
  · apply (sq_le_sq₀ (norm_nonneg _) ha).mp
    rw [squared]
    refine le_trans (le_of_eq (integral_congr_ae ?_)) hb
    filter_upwards [hm.coeFn_toLp,ht] with t h₁ h₂
    rwa [h₁]
  filter_upwards [hm.coeFn_toLp,he] with t h₁ h₂
  rw [h₁]
  exact (Real.le_sqrt (mul_nonneg (Real.exp_pos _).le (endNorm_nonneg _ _))
    ((sq_nonneg _).trans h₂)).mpr h₂

theorem add_precise (h : sourceBudget R w η f A) (k : sourceBudget R w η g B)
    (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hf : ∀ᵐ t ∂half, MemLp (f t) 2 (endMeasure (lengthAt R w t)))
    (hg : ∀ᵐ t ∂half, MemLp (g t) 2 (endMeasure (lengthAt R w t))) :
    sourceBudget R w η (f+g) (A+B) := by
  obtain ⟨u,hu,eu⟩ := h.root ha
  obtain ⟨v,hv,ev⟩ := k.root hb
  have hm := Lp.memLp (u+v)
  refine ⟨fun t => ((u+v) t)^2, (memLp_two_iff_integrable_sq hm.1).mp hm,?_,?_⟩
  · rw [← squared]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans (add_le_add hu hv)) 2
  filter_upwards [hf,hg,eu,ev,Lp.coeFn_add u v] with t h₁ h₂ he hj ht
  apply pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le (endNorm_nonneg _ _))
  rw [ht,Pi.add_apply,Pi.add_apply]
  have hs : endNorm (lengthAt R w t) (f t+g t) ≤
      endNorm (lengthAt R w t) (f t) + endNorm (lengthAt R w t) (g t) := by
    rw [endNorm_lp (h₁.add h₂), MemLp.toLp_add, endNorm_lp h₁, endNorm_lp h₂]
    exact norm_add_le _ _
  refine (mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le).trans ?_
  rw [mul_add]
  exact add_le_add he hj

private theorem mul_bound {c u : ℝ → ℝ} {L : ℝ}
    (hc : Continuous c) (hu : Continuous u) (he : ∀ x ∈ Icc 0 L, |c x| ≤ A) :
    (endNorm L (c*u))^2 ≤ A^2 * (endNorm L u)^2 := by
  unfold endNorm
  rw [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _), ← integral_const_mul]
  have hx := read_mem (hc.mul hu) L
  have hy := read_mem hu L
  refine integral_mono_ae ((memLp_two_iff_integrable_sq hx.1).mp hx)
    (((memLp_two_iff_integrable_sq hy.1).mp hy).const_mul _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx'
  rw [Pi.mul_apply,mul_pow]
  exact mul_le_mul_of_nonneg_right (by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (he x (Ioc_subset_Icc_self hx')) 2)
    (sq_nonneg _)

theorem mul_field (h : sourceBudget R w η f B) (c : ℝ → ℝ → ℝ)
    (hc : ∀ t, Continuous (c t)) (hf : ∀ t, Continuous (f t))
    (he : ∀ᵐ t ∂half, ∀ x ∈ Icc 0 (lengthAt R w t), |c t x| ≤ A) :
    sourceBudget R w η (c*f) (A*B) := by
  obtain ⟨H,hi,hb,hh⟩ := h
  refine ⟨fun t => A^2*H t,hi.const_mul _,?_,?_⟩
  · rw [integral_const_mul,mul_pow]
    exact mul_le_mul_of_nonneg_left hb (sq_nonneg _)
  filter_upwards [he,hh] with t ht hs
  rw [Pi.mul_apply,mul_pow]
  refine (mul_le_mul_of_nonneg_left (mul_bound (hc t) (hf t) ht) (sq_nonneg _)).trans ?_
  rw [mul_left_comm,← mul_pow]
  exact mul_le_mul_of_nonneg_left hs (sq_nonneg _)

#print axioms add_precise
#print axioms mul_field

end LengthGrowth.RotatingFront.Rows.Join.sourceBudget
