import LengthGrowth.ActualFlow.ReadLiftSlices

/-! Weighted zero extension of a real source on the moving interval.
An equality of spatial L² functions on almost every time slice suffices
for the choice of measurable representative. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000

def readsSource (R ω η : ℝ) (g : Forcing) (F : ℝ → ℝ → ℝ) : Prop :=
  ∀ᵐ t ∂half, ∀ᵐ x ∂half, g t x = if x ≤ lengthAt R ω t then
    ((Real.exp (η*t)*F t x : ℝ) : ℂ) else 0

variable {R ω η : ℝ} {f F : ℝ → ℝ → ℝ} {g : Forcing}

private theorem restrict_source (L : ℝ) : half.restrict (Iic L) = endMeasure L := by
  unfold half endMeasure
  rw [Measure.restrict_restrict measurableSet_Iic, inter_comm]
  rfl

private theorem slice_source {L c : ℝ} {u : H} {p : ℝ → ℝ}
    (he : ∀ᵐ x ∂half, u x = if x ≤ L then ((c*p x : ℝ) : ℂ) else 0) :
    ‖u‖^2 = (c*endNorm L p)^2 := by
  have eq : ∀ᵐ x ∂half, inner ℝ (u x) (u x) =
      (Iic L).indicator (fun y => (c*p y)^2) x := by
    filter_upwards [he] with x hx
    rw [real_inner_self_eq_norm_sq, hx]
    by_cases h : x ≤ L
    · rw [if_pos h, indicator_of_mem (mem_Iic.mpr h), Complex.norm_real, Real.norm_eq_abs, sq_abs]
    · rw [if_neg h, indicator_of_notMem (mt mem_Iic.mp h), norm_zero, zero_pow (by decide : 2 ≠ 0)]
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, integral_congr_ae eq,
    integral_indicator measurableSet_Iic, restrict_source, endNorm, mul_pow,
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
  simp_rw [mul_pow]
  exact integral_const_mul _ _

theorem readsSource.norm_sq (h : readsSource R ω η g F) :
    ‖g‖^2 = ∫ t, (Real.exp (η*t) * endNorm (lengthAt R ω t) (F t))^2 ∂half := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h] with t ht
  rw [real_inner_self_eq_norm_sq]
  exact slice_source ht

theorem readsSource.congr (h : readsSource R ω η g f)
    (he : ∀ᵐ t ∂half, F t =ᵐ[endMeasure (lengthAt R ω t)] f t) :
    readsSource R ω η g F := by
  filter_upwards [h,he] with t ht hx
  rw [← restrict_source] at hx
  filter_upwards [ht, (ae_restrict_iff' measurableSet_Iic).mp hx] with x h₁ h₂
  by_cases h' : x ≤ lengthAt R ω t
  · rw [h₁, h₂ h']
  · rw [h₁, if_neg h', if_neg h']

theorem source_lift (hf : Measurable (Function.uncurry F))
    (hm : ∀ᵐ t ∂half, MemLp (F t) 2 (endMeasure (lengthAt R ω t)))
    (hi : Integrable (fun t => (Real.exp (η*t) * endNorm (lengthAt R ω t) (F t))^2) half) :
    ∃ g : Forcing, readsSource R ω η g F := by
  let U (t x : ℝ) := if x ≤ lengthAt R ω t then ((Real.exp (η*t)*F t x : ℝ) : ℂ) else 0
  have hu : Measurable (Function.uncurry U) := by
    have hs := measurableSet_le (measurable_snd (α := ℝ) (β := ℝ))
      ((length_cont R ω).measurable.comp measurable_fst)
    have hd : Measurable (fun p : ℝ × ℝ => Real.exp (η*p.1)) := by fun_prop
    exact Measurable.ite hs (Complex.continuous_ofReal.measurable.comp (hd.mul hf)) measurable_const
  have hU : ∀ᵐ t ∂half, MemLp (U t) 2 half := by
    filter_upwards [hm] with t ht
    have h : MemLp (fun x => ((Real.exp (η*t)*F t x : ℝ) : ℂ)) 2
        (half.restrict (Iic (lengthAt R ω t))) := by
      rw [restrict_source]
      exact (ht.const_mul _).ofReal
    have he : U t = (Iic (lengthAt R ω t)).indicator
        (fun x => ((Real.exp (η*t)*F t x : ℝ) : ℂ)) := by
      funext x
      unfold U
      by_cases hx : x ≤ lengthAt R ω t
      · rw [if_pos hx, indicator_of_mem (mem_Iic.mpr hx)]
      · rw [if_neg hx, indicator_of_notMem (mt mem_Iic.mp hx)]
    rw [he]
    exact (memLp_indicator_iff_restrict measurableSet_Iic).mpr h
  obtain ⟨u,hc,he⟩ := measurable_slices hu hU
  have h : MemLp u 2 half := by
    apply (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
    apply hi.congr
    filter_upwards [he] with t ht
    exact (slice_source ht).symm
  refine ⟨h.toLp _, ?_⟩
  filter_upwards [h.coeFn_toLp,he] with t ht h'
  rw [ht]
  exact h'

theorem source_lift_ae (hf : Measurable (Function.uncurry f))
    (he : ∀ᵐ t ∂half, F t =ᵐ[endMeasure (lengthAt R ω t)] f t)
    (hm : ∀ᵐ t ∂half, MemLp (F t) 2 (endMeasure (lengthAt R ω t)))
    (hi : Integrable (fun t => (Real.exp (η*t) * endNorm (lengthAt R ω t) (F t))^2) half) :
    ∃ g : Forcing, readsSource R ω η g F := by
  have hm' : ∀ᵐ t ∂half, MemLp (f t) 2 (endMeasure (lengthAt R ω t)) := by
    filter_upwards [hm,he] with t h h' using h.ae_eq h'
  have hi' : Integrable (fun t => (Real.exp (η*t) * endNorm (lengthAt R ω t) (f t))^2) half := by
    apply hi.congr
    filter_upwards [he] with t h
    have en : endNorm (lengthAt R ω t) (F t) = endNorm (lengthAt R ω t) (f t) := by
      unfold endNorm
      apply congrArg Real.sqrt
      exact integral_congr_ae (h.mono fun _ hx => congrArg (fun y : ℝ => y^2) hx)
    rw [en]
  obtain ⟨g,hg⟩ := source_lift hf hm' hi'
  exact ⟨g,hg.congr he⟩

#print axioms readsSource.norm_sq
#print axioms source_lift
#print axioms source_lift_ae

end LengthGrowth.RotatingFront.Rows.Join
