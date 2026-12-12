import LengthGrowth.ActualFlow.ModeLower

/-! Remove the second spatial derivative from each projected lower-order
term by writing it as a flux derivative plus a continuous remainder.
The boundary product vanishes for every frequency. -/

noncomputable section
open MeasureTheory Set Filter
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 700000

def modeFlux (W : Fin 5 → ℝ → ℝ) (z : ℝ) : ℝ := (W 0 z)^2 * W 1 z

def modeRest (l : ℝ) (W : Fin 5 → ℝ → ℝ) (z : ℝ) : ℝ :=
  let w := W 0 z
  let p := W 1 z
  let A := fixedDrift l W z - z * fixedDrift l W 1
  2 * l⁻¹^2 * w * p^2 - w^5/2 + w/2 + A * l⁻¹ * p

/-- Only the open-interval derivative of the slope is needed. The two
end terms vanish by the sine at zero and the slope at one. -/
theorem ReadSlice.mode_flux {J : Fin 5 → ℝ → ℝ} (h : ReadSlice 1 J)
    (l : ℝ) (hd : Continuous (fixedDrift l J)) (ξ : ℝ) :
    modePair (fixedLower l J) (modeSin ξ) =
      (5/2)*l⁻¹^2*ξ * modePair (modeFlux J) (fun z => Real.cos (ξ*z)) +
        modePair (modeRest l J) (modeSin ξ) := by
  let a := (5/2)*l⁻¹^2
  let φ := fun z => -a * modeFlux J z * modeSin ξ z
  let U := fun z => fixedLower l J z * modeSin ξ z
  let V := fun z => modeFlux J z * Real.cos (ξ*z)
  let X := fun z => modeRest l J z * modeSin ξ z
  let Y := fun z => U z - (a * ξ * V z + X z)
  have hw := h.c₀
  have hp := h.c₁
  have hq := h.c₂
  have hf : Continuous (modeFlux J) := (hw.pow 2).mul hp
  have hr : Continuous (modeRest l J) := by unfold modeRest; fun_prop
  have hl : Continuous (fixedLower l J) := by unfold fixedLower; fun_prop
  have hs := modeSin_cont ξ
  have hφ : Continuous φ := (continuous_const.mul hf).mul hs
  have hu : Continuous U := hl.mul hs
  have hv : Continuous V := hf.mul (by fun_prop)
  have hx : Continuous X := hr.mul hs
  have hy : Continuous Y := hu.sub ((continuous_const.mul hv).add hx)
  have hder (z : ℝ) (hz : z ∈ Ioo (0:ℝ) 1) : HasDerivAt φ (Y z) z := by
    have hsin : HasDerivAt (modeSin ξ) (Real.cos (ξ*z)*ξ) z := by
      apply ((hasDerivAt_id' z).const_mul ξ).sin.congr_deriv
      ring
    have hflux := ((h.d₀ z).pow 2).mul (h.d₁ z hz)
    apply ((hflux.const_mul (-a)).mul hsin).congr_deriv
    simp only [Y,U,V,X,a,modeFlux,modeRest,fixedLower,modeSin,Pi.mul_apply,Pi.pow_apply]
    ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    zero_le_one hφ.continuousOn hder (hy.intervalIntegrable 0 1)
  have hz : φ 0 = 0 := by simp [φ,modeSin]
  have ho : φ 1 = 0 := by simp [φ,modeFlux,h.boundary.2.2.1]
  rw [intervalIntegral.integral_of_le zero_le_one,ho,hz,sub_zero] at hi
  have iu : Integrable U (endMeasure 1) := (hu.intervalIntegrable 0 1).1
  have iv : Integrable (fun z => a*ξ*V z) (endMeasure 1) :=
    (hv.intervalIntegrable 0 1).1.const_mul _
  have ix : Integrable X (endMeasure 1) := (hx.intervalIntegrable 0 1).1
  have ij : Integrable (fun z => a*ξ*V z + X z) (endMeasure 1) := iv.add ix
  unfold Y at hi
  rw [integral_sub iu ij,integral_add iv ix,integral_const_mul] at hi
  exact sub_eq_zero.mp hi

namespace UnitFlow

variable {R ω : ℝ} {l : ℝ → ℝ} {W : ℝ → Fin 5 → ℝ → ℝ} {Q : ℝ → ℝ → ℝ}
variable (h : UnitFlow R ω l W Q)
include h

theorem modeFlux_cont :
    Continuous (Function.uncurry (fun t => modeFlux (W t))) :=
  (h.weak.c₀.pow 2).mul h.weak.c₁

theorem modeRest_cont :
    Continuous (Function.uncurry (fun t => modeRest (l t) (W t))) := by
  have hk : Continuous (fun p : ℝ × ℝ => W p.1 0 p.2) := h.weak.c₀
  have hp : Continuous (fun p : ℝ × ℝ => W p.1 1 p.2) := h.weak.c₁
  have hl : Continuous (fun p : ℝ × ℝ => (l p.1)⁻¹) :=
    (h.length.comp continuous_fst).inv₀ fun p => (zero_lt_one.trans_le (h.lower p.1)).ne'
  have hd := h.drift_cont
  have he : Continuous (fun p : ℝ × ℝ => fixedDrift (l p.1) (W p.1) 1) :=
    h.drift_cont.comp (continuous_fst.prodMk continuous_const)
  have ha := hd.sub (continuous_snd.mul he)
  exact ((((((continuous_const (y := (2:ℝ))).mul (hl.pow 2)).mul hk).mul
    (hp.pow 2)).sub ((hk.pow 5).div_const 2)).add (hk.div_const 2)).add ((ha.mul hl).mul hp)

theorem mode_flux_all :
    ∀ᵐ t ∂half, ∀ ξ : ℝ,
      modePair (fixedLower (l t) (W t)) (modeSin ξ) =
        (5/2)*(l t)⁻¹^2*ξ * modePair (modeFlux (W t)) (fun z => Real.cos (ξ*z)) +
          modePair (modeRest (l t) (W t)) (modeSin ξ) := by
  filter_upwards [h.weak.space] with t ht
  rw [show lengthAt 1 0 t = 1 by simp [lengthAt]] at ht
  exact ht.mode_flux (l t) (h.drift_cont.comp ((continuous_const (y := t)).prodMk continuous_id'))

theorem mode_flux :
    ∀ᵐ t ∂half, ∀ ξ : ℝ, Real.cos ξ = 0 →
      modePair (fixedLower (l t) (W t)) (modeSin ξ) =
        (5/2)*(l t)⁻¹^2*ξ * modePair (modeFlux (W t)) (fun z => Real.cos (ξ*z)) +
          modePair (modeRest (l t) (W t)) (modeSin ξ) := by
  filter_upwards [h.mode_flux_all] with t ht
  exact fun ξ _ => ht ξ

end UnitFlow
end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.ReadSlice.mode_flux
#print axioms LengthGrowth.RotatingFront.Rows.Join.UnitFlow.modeFlux_cont
#print axioms LengthGrowth.RotatingFront.Rows.Join.UnitFlow.modeRest_cont
#print axioms LengthGrowth.RotatingFront.Rows.Join.UnitFlow.mode_flux_all
#print axioms LengthGrowth.RotatingFront.Rows.Join.UnitFlow.mode_flux

