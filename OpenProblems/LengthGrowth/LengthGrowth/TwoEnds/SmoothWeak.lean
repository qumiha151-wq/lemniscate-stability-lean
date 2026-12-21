import LengthGrowth.TwoEnds.StripPair

/-! # Recover the complex weighted weak law from classical time derivatives -/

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

theorem smooth_weak {u v : ℝ → ℝ → ℂ} {F G : Forcing}
    (hl : 1 ≤ l) (hw : 0 ≤ w)
    (hu : Continuous (Function.uncurry u)) (hv : Continuous (Function.uncurry v))
    (hd : ∀ t x, HasDerivAt (fun r => u r x) (v t x + (η:ℂ) * u t x) t)
    (e : Reads F u) (d : Reads G v) : WeakOn l w η F G := by
  intro Z
  let b := fun t x => density η (Z.f (t,x)) (Z.dt t x) (u t x) (v t x)
  let B := pairFn η (fun t x => Z.f (t,x)) Z.dt F G
  have hc : Continuous (Function.uncurry b) :=
    ((Complex.continuous_conj.comp Z.dt_cont).mul hu).add
      ((Complex.continuous_conj.comp Z.smooth.continuous).mul
        (hv.add (continuous_const.mul hu)))
  have o (t x : ℝ) (h : t ≤ 0 ∨ Z.M ≤ t ∨ x ≤ 0 ∨ lengthAt l w t ≤ x) : b t x = 0 := by
    obtain ⟨hf,hm⟩ := Z.off t x h
    simp [b,density,Test.dt,hf,hm]
  have j (x : ℝ) : (∫ t in (0:ℝ)..Z.M, b t x) = 0 := by
    have der (t : ℝ) : HasDerivAt (fun r => conj (Z.f (r,x)) * u r x) (b t x) t :=
      (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
        (Z.dt_deriv t x)).mul (hd t x)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => der t)
      ((hc.uncurry_right x).intervalIntegrable 0 Z.M),
      (Z.off Z.M x (.inr (.inl le_rfl))).1,(Z.off 0 x (.inl le_rfl)).1]
    simp
  have he : ∀ᵐ t ∂half, b t =ᵐ[volume.restrict (Ioc 0 (lengthAt l w t))] B t := by
    filter_upwards [e,d] with t r s
    have sub : volume.restrict (Ioc 0 (lengthAt l w t)) ≤ half :=
      Measure.restrict_mono (fun _ hx => hx.1) le_rfl
    filter_upwards [ae_mono sub r,ae_mono sub s] with x hx hy
    unfold B pairFn b
    rw [hx,hy]
  obtain ⟨hi,ht,hz⟩ := strip_integral hl hw Z hc o j
  have eq : (fun t => ∫ x in Ioc 0 (lengthAt l w t), b t x) =ᵐ[half]
      (fun t => ∫ x in Ioc 0 (lengthAt l w t), B t x) :=
    he.mono fun _ ht => integral_congr_ae ht
  refine ⟨?_,ht.congr eq,(integral_congr_ae eq).symm.trans hz⟩
  filter_upwards [he,hi] with t e' i'
  exact i'.congr e'

end Closing

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Closing.smooth_weak
