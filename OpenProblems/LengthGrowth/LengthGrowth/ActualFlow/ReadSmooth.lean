import LengthGrowth.ActualFlow.ReadTop

/-! The time-test identity for a smooth correction. The test is already zero
outside the moving strip, so the time integration can be done on each
fixed spatial line without any contribution from the moving endpoint. -/

noncomputable section
open MeasureTheory Set Filter
namespace LengthGrowth.RotatingFront.Rows.Join

set_option maxHeartbeats 750000

private theorem strip_integral {R ω : ℝ} (hr : 1 ≤ R) (hw : 0 ≤ ω)
    (z : Test R ω) {b : ℝ → ℝ → ℝ} (hc : Continuous (Function.uncurry b))
    (ho : ∀ t x : ℝ, t ≤ 0 ∨ z.M ≤ t ∨ x ≤ 0 ∨ lengthAt R ω t ≤ x → b t x = 0)
    (he : ∀ x, (∫ t in (0:ℝ)..z.M, b t x) = 0) :
    (∀ᵐ t ∂half, IntegrableOn (b t) (Ioc 0 (lengthAt R ω t))) ∧
    Integrable (fun t => ∫ x in Ioc 0 (lengthAt R ω t), b t x) half ∧
    (∫ t, (∫ x in Ioc 0 (lengthAt R ω t), b t x) ∂half) = 0 := by
  have hM := zero_le_one.trans z.pos
  have compact : HasCompactSupport (Function.uncurry b) := by
    apply HasCompactSupport.of_support_subset_isCompact
      ((isCompact_Icc (a := (0:ℝ)) (b := z.M)).prod
        (isCompact_Icc (a := (0:ℝ)) (b := R+ω*z.M)))
    rintro ⟨t,x⟩ hb
    change b t x ≠ 0 at hb
    have ht : 0 < t := lt_of_not_ge fun h => hb (ho t x (.inl h))
    have hm : t < z.M := lt_of_not_ge fun h => hb (ho t x (.inr (.inl h)))
    have hx : 0 < x := lt_of_not_ge fun h => hb (ho t x (.inr (.inr (.inl h))))
    have hl : x < lengthAt R ω t := lt_of_not_ge fun h => hb (ho t x (.inr (.inr (.inr h))))
    rw [lengthAt,max_eq_left ht.le] at hl
    exact ⟨⟨ht.le,hm.le⟩,hx.le,hl.le.trans (add_le_add_right (mul_le_mul_of_nonneg_left hm.le hw) R)⟩
  have hi : Integrable (Function.uncurry b) (half.prod volume) :=
    hc.integrable_of_hasCompactSupport compact
  have full (t : ℝ) : (∫ x in Ioc 0 (lengthAt R ω t), b t x) = ∫ x, b t x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rcases le_or_gt x 0 with h|h
    · exact ho t x (.inr (.inr (.inl h)))
    exact ho t x (.inr (.inr (.inr (le_of_not_ge fun h' => hx ⟨h,h'⟩))))
  refine ⟨Eventually.of_forall fun t => ?_,?_⟩
  · have hl : 0 ≤ lengthAt R ω t := (zero_le_one.trans hr).trans (length_min hw R t)
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hl).mp
      ((hc.uncurry_left t).intervalIntegrable _ _)
  simp_rw [full]
  refine ⟨hi.integral_prod_left,?_⟩
  rw [integral_integral_swap hi]
  refine Eq.trans ?_ (show (∫ _x : ℝ, (0:ℝ)) = 0 by simp)
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  change (∫ t, b t x ∂half) = 0
  have ht : (∫ t in Ioc 0 z.M, b t x ∂half) = ∫ t, b t x ∂half := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    rcases le_or_gt t 0 with h|h
    · exact ho t x (.inl h)
    exact ho t x (.inr (.inl (le_of_not_ge fun h' => ht ⟨h,h'⟩)))
  rw [← ht,half,Measure.restrict_restrict_of_subset (show Ioc 0 z.M ⊆ Ioi (0:ℝ) from
    fun _ h => h.1),← intervalIntegral.integral_of_le hM,he]

theorem read_smooth {R ω : ℝ} {u v : ℝ → ℝ → ℝ}
    (hr : 1 ≤ R) (hw : 0 ≤ ω)
    (hu : Continuous (Function.uncurry u)) (hv : Continuous (Function.uncurry v))
    (hd : ∀ t x, HasDerivAt (fun r => u r x) (v t x) t) (z : Test R ω) :
    let b := fun t x => (z.dt t x).re * u t x + (z.f (t,x)).re * v t x
    (∀ᵐ t ∂half, IntegrableOn (b t) (Ioc 0 (lengthAt R ω t))) ∧
    Integrable (fun t => ∫ x in Ioc 0 (lengthAt R ω t), b t x) half ∧
    (∫ t, (∫ x in Ioc 0 (lengthAt R ω t), b t x) ∂half) = 0 := by
  let b := fun t x => (z.dt t x).re * u t x + (z.f (t,x)).re * v t x
  have hc : Continuous (Function.uncurry b) :=
    ((Complex.continuous_re.comp z.dt_cont).mul hu).add
      ((Complex.continuous_re.comp z.smooth.continuous).mul hv)
  refine strip_integral hr hw z hc ?_ ?_
  · intro t x h
    obtain ⟨hf,hf'⟩ := z.off t x h
    simp [Test.dt,hf,hf']
  · intro x
    have der (t : ℝ) : HasDerivAt (fun r => (z.f (r,x)).re * u r x) (b t x) t :=
      (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (z.dt_deriv t x)).mul (hd t x)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => der t)
      ((hc.uncurry_right x).intervalIntegrable 0 z.M),
      (z.off z.M x (.inr (.inl le_rfl))).1,(z.off 0 x (.inl le_rfl)).1]
    simp

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.read_smooth
