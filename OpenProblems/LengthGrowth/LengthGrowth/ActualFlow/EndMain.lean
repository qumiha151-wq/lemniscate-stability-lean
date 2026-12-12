import LengthGrowth.ActualFlow.EndSelect

/-! Elimination theorem with an explicit trace threshold and asymptotic
length offset. There is no time differentiability premise on the input. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Quarter Matching


variable {a : Profile} {R D η P : ℝ} {u v : ℝ → ℝ → ℝ}

theorem EndPath.zero (a : Profile) (R η : ℝ) : EndPath a R η 0 0 0 := by
  refine ⟨measurable_const,measurable_const,Eventually.of_forall fun _ => EndSlice.zero _,
    Eventually.of_forall fun t => ?_⟩
  simp only [Pi.zero_apply,endNorm_zero,add_zero,zero_mul,le_refl]

theorem EndPath.size (h : EndPath a R η P u v) (H : EndReady a R D) (hη : 0 < η)
    (hP : 0 ≤ P) (hp : Real.sqrt R * P ≤ endRadius D a.w η) :
    (∫ t, |selectedRate a R u t| ∂half) ≤
      3/2 * (∫ t, endTail a D (lengthAt R a.w t) ∂half) +
      2*D * (endCost a.w η * Real.sqrt R * P) := by
  have hz := EndPath.zero a R η
  have h₀ : Real.sqrt R * 0 ≤ endRadius D a.w η := by
    rw [mul_zero]
    exact (endRadius_pos H.control.pos H.speed hη).le
  have hu := h.data H hη hP hp
  have hw := hz.data H hη le_rfl h₀
  have hi : Integrable (selectedRate a R u) half := ((H.select hu).1.velocity H hu).1
  have hj : Integrable (selectedRate a R 0) half := ((H.select hw).1.velocity H hw).1
  have hj' := ((H.select hw).1.velocity H hw).2
  simp only [lengthBound,endBudget,endSize,Pi.zero_apply,endNorm_zero,add_zero,mul_zero] at hj'
  have hl := (h.lipschitz hz H hη hP le_rfl hp h₀ hP (by
    simpa only [Pi.zero_apply,sub_zero] using h.bound)).1
  refine le_trans ?_ (add_le_add hj' hl)
  change _ ≤ (∫ t, |selectedRate a R 0 t| ∂half) +
    ∫ t, |selectedRate a R u t - selectedRate a R 0 t| ∂half
  rw [← integral_add hj.abs (show Integrable (fun t =>
    |selectedRate a R u t - selectedRate a R 0 t|) half from (hi.sub hj).abs)]
  apply integral_mono hi.abs (hj.abs.add (hi.sub hj).abs)
  intro t
  change |selectedRate a R u t| ≤ |selectedRate a R 0 t| +
    |selectedRate a R u t - selectedRate a R 0 t|
  simpa only [add_sub_cancel] using
    abs_add_le (selectedRate a R 0 t) (selectedRate a R u t - selectedRate a R 0 t)

theorem eliminate_length (ha : Matching.Front a) (hw : 0 < a.w) (hη : 0 < η) :
    ∃ D T : ℝ, 0 < D ∧ 0 < T ∧ 0 < endRadius D a.w η ∧
      ∀ᶠ R : ℝ in atTop, EndReady a R D ∧
        ∀ {P : ℝ} {u v : ℝ → ℝ → ℝ}, 0 ≤ P → Real.sqrt R * P ≤ endRadius D a.w η →
          EndPath a R η P u v →
          let b := lengthOffset a R u
          let p := selectedRate a R u
          let ℓ := actualQuarter a R b
          LengthLaw a R u b ∧ (∀ c, LengthLaw a R u c → c = b) ∧
          b 0 = 0 ∧ ℓ 0 = R ∧ (∀ t, |b t| ≤ 3/8) ∧
          (∀ T, AbsolutelyContinuousOnInterval b 0 T) ∧
          Integrable p half ∧
          (∫ t, |p t| ∂half) ≤ T * Real.exp (-(1/128)*R) +
            2*D * (endCost a.w η * Real.sqrt R * P) ∧
          (∀ᵐ t ∂half, HasDerivAt b (p t) t ∧
            HasDerivAt ℓ (-G (restore a (lengthAt R a.w t) (b t) (u t)) (ℓ t)) t) ∧
          Tendsto (fun t => ℓ t - a.w*t) atTop (𝓝 (R + ∫ s, p s ∂half)) := by
  obtain ⟨D,hD,hd⟩ := end_ready ha hw
  obtain ⟨T,hT,ht⟩ := end_tail_integral ha hw hD
  refine ⟨D,3/2*T,hD,by positivity,endRadius_pos hD hw hη,?_⟩
  filter_upwards [hd] with R H
  refine ⟨H,?_⟩
  intro P u v hP hp h
  have hu := h.data H hη hP hp
  obtain ⟨hb,hb'⟩ := H.select hu
  obtain ⟨hr,_,hc,he,hl⟩ := hb.actual H hu
  refine ⟨hb,hb',hb.start,hr,(hb.variation H hu).2,hc,(hb.velocity H hu).1,
    (h.size H hη hP hp).trans (add_le_add ?_ le_rfl),he,hl⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (ht R (by linarith [H.start])).2 (by norm_num)


end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.EndPath.size
#print axioms LengthGrowth.RotatingFront.Rows.Join.eliminate_length
