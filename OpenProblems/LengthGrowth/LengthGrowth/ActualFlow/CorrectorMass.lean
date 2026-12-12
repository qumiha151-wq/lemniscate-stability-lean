import LengthGrowth.ActualFlow.CorrectorScale
import LengthGrowth.ActualFlow.CorrectorEnvelope

/-! An independent mass correction for prescribed turning. It has unit
mass and zero cosine moment, exactly for each positive scale. -/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ContDiff
namespace LengthGrowth.RotatingFront.Corrector

def massMode (χ : ℝ → ℝ) (y : ℝ) : ℝ := (-1/2) * (χ y + deriv (deriv χ) y)

variable {χ ζ : ℝ → ℝ} {q M : ℝ}

theorem mass_support (hs : Function.support ζ ⊆ Ioo (1/4) (1/2)) (q y : ℝ)
    (hy : q*y < 1/4 ∨ 1/2 < q*y) : massMode (window ζ q) =ᶠ[𝓝 y] 0 := by
  have hw := window_zero hs q y hy
  filter_upwards [hw, hw.deriv.deriv] with x hx hd
  simp [massMode, hx, hd]

theorem mass_smooth (h : ContDiff ℝ ∞ χ) : ContDiff ℝ 4 (massMode χ) := by
  have h₆ : ContDiff ℝ 6 χ := smooth_nat h 6
  have h₅ : ContDiff ℝ 5 (deriv χ) := h₆.deriv'
  have h₄ : ContDiff ℝ 4 (deriv (deriv χ)) := h₅.deriv'
  exact contDiff_const.mul ((smooth_nat h 4).add h₄)

theorem mass_jet (h : ContDiff ℝ ∞ χ) (n : ℕ) (hn : n ≤ 4) (y : ℝ) :
    iteratedDeriv n (massMode χ) y =
      (-1/2) * (iteratedDeriv n χ y + iteratedDeriv (n+2) χ y) := by
  have h₆ : ContDiff ℝ 6 χ := smooth_nat h 6
  have h₅ : ContDiff ℝ 5 (deriv χ) := h₆.deriv'
  have h₄ : ContDiff ℝ 4 (deriv (deriv χ)) := h₅.deriv'
  have hd : ContDiff ℝ n (deriv (deriv χ)) := h₄.of_le (by exact_mod_cast hn)
  unfold massMode
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_add (smooth_nat h n).contDiffAt
    hd.contDiffAt, iteratedDeriv_succ', iteratedDeriv_succ']

theorem mass_bound (hζ : ContDiff ℝ ∞ ζ)
    (hb : ∀ n : ℕ, n ≤ 6 → ∀ y : ℝ, |iteratedDeriv n ζ y| ≤ M)
    (hp : 0 < q) (hq : q ≤ 1) (y : ℝ) (j n : ℕ) (hj : j ≤ n) (hn : n ≤ 4) :
    |iteratedDeriv n (massMode (window ζ q)) y| ≤ 2*q*(q^j*M) := by
  rw [mass_jet (window_smooth hζ q) n hn y]
  have a := abs_le.mp (window_bound hζ hb hp hq y hj (by omega))
  have b := abs_le.mp (window_bound hζ hb hp hq y (n := n+2) (j := j) (by omega) (by omega))
  rw [abs_le]
  constructor <;> linarith only [a, b]

private theorem mass_cos {a b : ℝ} (h : ContDiff ℝ ∞ χ)
    (ha : χ a = 0) (hb : χ b = 0) (hda : deriv χ a = 0) (hdb : deriv χ b = 0) :
    (∫ y in a..b, Real.cos y * massMode χ y) = 0 := by
  let P := fun y => (-1/2) * (deriv χ y * Real.cos y + χ y * Real.sin y)
  have d : ContDiff ℝ 2 χ := smooth_nat h 2
  have d' : ContDiff ℝ 1 (deriv χ) := d.deriv'
  have hp (y : ℝ) : HasDerivAt P (Real.cos y * massMode χ y) y := by
    have u := (d.differentiable (by norm_num) y).hasDerivAt
    have v := (d'.differentiable one_ne_zero y).hasDerivAt
    apply (((v.mul (Real.hasDerivAt_cos y)).add
      (u.mul (Real.hasDerivAt_sin y))).const_mul (-1/2)).congr_deriv
    unfold massMode
    ring
  have c := Real.continuous_cos.mul (mass_smooth h).continuous
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hp y)
    (c.intervalIntegrable a b)]
  simp [P, ha, hb, hda, hdb]

theorem mass_calibration (hζ : ContDiff ℝ ∞ ζ)
    (hs : Function.support ζ ⊆ Ioo (1/4) (1/2))
    (hi : (∫ y in (0:ℝ)..1, ζ y) = 1) (hp : 0 < q) :
    (∫ y in (0:ℝ)..q⁻¹, massMode (window ζ q) y) = 1 ∧
      ∀ C : ℝ, (∫ y in (0:ℝ)..q⁻¹, (C - Real.cos y) * massMode (window ζ q) y) = C := by
  have hw := window_smooth hζ q
  have e := window_zero hs q 0 (by norm_num)
  have g := window_zero hs q q⁻¹ (by rw [mul_inv_cancel₀ hp.ne']; norm_num)
  have e' : deriv (window ζ q) 0 = 0 := by simpa using e.deriv_eq
  have g' : deriv (window ζ q) q⁻¹ = 0 := by simpa using g.deriv_eq
  have h₂ : ContDiff ℝ 2 (window ζ q) := smooth_nat hw 2
  have h₁ : ContDiff ℝ 1 (deriv (window ζ q)) := h₂.deriv'
  obtain ⟨dd, cd⟩ := contDiff_one_iff_deriv.mp h₁
  have hmass : (∫ y in (0:ℝ)..q⁻¹, massMode (window ζ q) y) = 1 := by
    unfold massMode
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hw.continuous.intervalIntegrable ..) (cd.intervalIntegrable ..),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => (dd y).hasDerivAt)
        (cd.intervalIntegrable ..), g', e', sub_zero, add_zero]
    unfold window
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left ζ hp.ne',
      mul_zero, mul_inv_cancel₀ hp.ne', hi, smul_eq_mul]
    field_simp
  refine ⟨hmass, fun C => ?_⟩
  have cm := (mass_smooth hw).continuous
  have cc : Continuous (fun y => Real.cos y * massMode (window ζ q) y) :=
    Real.continuous_cos.mul cm
  simp_rw [sub_mul]
  rw [intervalIntegral.integral_sub ((cm.const_mul C).intervalIntegrable ..)
    (cc.intervalIntegrable ..), intervalIntegral.integral_const_mul,
    hmass, mass_cos hw e.eq_of_nhds g.eq_of_nhds e' g', mul_one, sub_zero]

#print axioms mass_support
#print axioms mass_smooth
#print axioms mass_bound
#print axioms mass_calibration

end LengthGrowth.RotatingFront.Corrector
