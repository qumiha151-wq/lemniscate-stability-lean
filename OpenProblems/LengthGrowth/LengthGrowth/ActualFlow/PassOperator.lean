import LengthGrowth.ActualFlow.ReadGapSub
import LengthGrowth.ActualFlow.ScalePrimitivePull

/-! A closed system on the unit interval. The last column enters only
through a constant-in-space multiple of the fourth derivative. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Quarter Matching
open Edge Corrector

def fixedDrift (l : ℝ) (W : Fin 5 → ℝ → ℝ) (z : ℝ) :=
  -W 0 z * (l⁻¹ * W 1 z) + l * ∫ y in (0:ℝ)..z,
    (l⁻¹ * W 1 y)^2 + (1 - (W 0 y)^4)/2

def fixedLower (l : ℝ) (W : Fin 5 → ℝ → ℝ) (z : ℝ) :=
  let k := W 0 z
  let p := l⁻¹ * W 1 z
  let q := l⁻¹ ^ 2 * W 2 z
  let A := fixedDrift l W z - z*fixedDrift l W 1
  show ℝ from -(5/2)*k^2*q - 3*k*p^2 - 1/2*k^5 + 1/2*k + A*p

def fixedRhs (l : ℝ) (W : Fin 5 → ℝ → ℝ) (z : ℝ) :=
  -(l⁻¹ ^ 4) * W 4 z + fixedLower l W z

variable {l : ℝ} {W : Fin 5 → ℝ → ℝ} {k : ℝ → ℝ}

private theorem pull_deriv (hl : 0 < l) (he : ∀ y, k (l*y) = W 0 y) (n : ℕ) (z : ℝ) :
    iteratedDeriv n k (l*z) = l⁻¹ ^ n * iteratedDeriv n (W 0) z := by
  have eq : physical l (W 0) = k := by
    funext s
    rw [physical,← he,mul_div_cancel₀ _ hl.ne']
  have h := physical_deriv_any hl (W 0) n z
  rwa [eq] at h

theorem pass_drift (h : ∀ y, HasDerivAt (W 0) (W 1 y) y)
    (hl : 0 < l) (he : ∀ y, k (l*y) = W 0 y) (z : ℝ) :
    G k (l*z) = fixedDrift l W z := by
  have h₁ (y : ℝ) : deriv k (l*y) = l⁻¹ * W 1 y := by
    simpa only [iteratedDeriv_one,pow_one,(h y).deriv] using pull_deriv hl he 1 y
  rw [G,scaled_integral l z]
  simp only [he,h₁,fixedDrift]

theorem ReadSlice.rhs_pull (h : ReadSlice 1 W)
    (hl : 0 < l) (he : ∀ y, k (l*y) = W 0 y) :
    ∀ᵐ z ∂endMeasure 1, B k (l*z) - G k l*z*deriv k (l*z) = fixedRhs l W z := by
  have hg : G k l = fixedDrift l W 1 := by simpa using pass_drift h.d₀ hl he 1
  filter_upwards [h.identify] with z hz
  have hd (i : Fin 5) : iteratedDeriv i.val k (l*z) = l⁻¹ ^ i.val * W i z := by
    rw [pull_deriv hl he,hz i]
  have h₁ : deriv k (l*z) = l⁻¹ * W 1 z := by simpa using hd 1
  have h₂ : deriv (deriv k) (l*z) = l⁻¹ ^ 2 * W 2 z := by
    have hh : iteratedDeriv 2 k (l*z) = l⁻¹ ^ 2 * W 2 z := hd 2
    simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using hh
  have h₄ : deriv (deriv (deriv (deriv k))) (l*z) = l⁻¹ ^ 4 * W 4 z := by
    have hh : iteratedDeriv 4 k (l*z) = l⁻¹ ^ 4 * W 4 z := hd 4
    simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using hh
  rw [B,h₁,h₂,h₄,pass_drift h.d₀ hl he,hg,he]
  dsimp only [fixedRhs,fixedLower]
  ring

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.ReadSlice.rhs_pull
