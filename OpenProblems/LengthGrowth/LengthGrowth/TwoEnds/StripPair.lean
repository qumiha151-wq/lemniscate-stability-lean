import LengthGrowth.TwoEnds.PulseRates

/-! # Banach-valued test identities on the moving interval -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows

open Join Corrector
open Real
open LengthGrowth.Inflections
namespace Closing

variable {a : Profile} {m l R D C : ℝ} {n : ℤ} {k f g : ℝ → ℝ}

variable {w η A B M N : ℝ} {ψ φ : ℝ → ℝ}

variable {P : Loads → PairFields → Prop}

variable {S : Loads →L[ℝ] PairFields}
variable (p : Side a l D) (q : Side a m D)

variable (W : Pulses l M N a.w η)

variable {i : ℕ} {t x : ℝ} {z : Targets}

theorem strip_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {R w : ℝ} (hr : 1 ≤ R) (hw : 0 ≤ w)
    (z : Test R w) {b : ℝ → ℝ → E} (hc : Continuous (Function.uncurry b))
    (ho : ∀ t x : ℝ, t ≤ 0 ∨ z.M ≤ t ∨ x ≤ 0 ∨ lengthAt R w t ≤ x → b t x = 0)
    (he : ∀ x, (∫ t in (0:ℝ)..z.M, b t x) = 0) :
    (∀ᵐ t ∂half, IntegrableOn (b t) (Ioc 0 (lengthAt R w t))) ∧
    Integrable (fun t => ∫ x in Ioc 0 (lengthAt R w t), b t x) half ∧
    (∫ t, (∫ x in Ioc 0 (lengthAt R w t), b t x) ∂half) = 0 := by
  have hM := zero_le_one.trans z.pos
  have compact : HasCompactSupport (Function.uncurry b) := by
    apply HasCompactSupport.of_support_subset_isCompact
      ((isCompact_Icc (a := (0:ℝ)) (b := z.M)).prod
        (isCompact_Icc (a := (0:ℝ)) (b := R+w*z.M)))
    rintro ⟨t,x⟩ hb
    change b t x ≠ 0 at hb
    have ht : 0 < t := lt_of_not_ge fun h => hb (ho t x (.inl h))
    have hm : t < z.M := lt_of_not_ge fun h => hb (ho t x (.inr (.inl h)))
    have hx : 0 < x := lt_of_not_ge fun h => hb (ho t x (.inr (.inr (.inl h))))
    have hl : x < lengthAt R w t := lt_of_not_ge fun h => hb (ho t x (.inr (.inr (.inr h))))
    rw [lengthAt,max_eq_left ht.le] at hl
    exact ⟨⟨ht.le,hm.le⟩,hx.le,hl.le.trans (add_le_add_right (mul_le_mul_of_nonneg_left hm.le hw) R)⟩
  have hi : Integrable (Function.uncurry b) (half.prod volume) :=
    hc.integrable_of_hasCompactSupport compact
  have full (t : ℝ) : (∫ x in Ioc 0 (lengthAt R w t), b t x) = ∫ x, b t x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rcases le_or_gt x 0 with h|h
    · exact ho t x (.inr (.inr (.inl h)))
    exact ho t x (.inr (.inr (.inr (le_of_not_ge fun h' => hx ⟨h,h'⟩))))
  refine ⟨Eventually.of_forall fun t => ?_,?_⟩
  · have hl : 0 ≤ lengthAt R w t := (zero_le_one.trans hr).trans (length_min hw R t)
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hl).mp
      ((hc.uncurry_left t).intervalIntegrable _ _)
  simp_rw [full]
  refine ⟨hi.integral_prod_left,?_⟩
  rw [integral_integral_swap hi]
  refine Eq.trans ?_ (show (∫ _x : ℝ, (0:E)) = 0 by simp)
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

end Closing

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Closing.strip_integral
