import Migration.Carrier.Frequency.JacobiCoefficients

/-! # Pair the two real jets and identify their divergence-form equation -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Frequency
variable {V W : Jet} {ξ μ : ℝ}

theorem pair_expr (f g : ℝ → ℝ) (x : ℝ) :
    pairC f g x = (f x:ℂ) + (g x:ℂ) * Complex.I := by
  apply Complex.ext <;> simp [pairC]

theorem pair_deriv {f g r t : ℝ → ℝ}
    (a : ∀ x, HasDerivAt f (r x) x) (b : ∀ x, HasDerivAt g (t x) x) (x : ℝ) :
    HasDerivAt (pairC f g) (pairC r t x) x := by
  rw [show pairC f g = _ from funext (pair_expr f g),pair_expr]
  exact (a x).ofReal_comp.add ((b x).ofReal_comp.mul_const _)

theorem pair_cont {f g : ℝ → ℝ} (a : Continuous f) (b : Continuous g) :
    Continuous (pairC f g) := by
  rw [show pairC f g = _ from funext (pair_expr f g)]
  exact (Complex.continuous_ofReal.comp a).add
    ((Complex.continuous_ofReal.comp b).mul continuous_const)

theorem jet_chain (V W : Jet) :
    Chain (Jet.value V W) (pairC V.u W.u) (pairC V.w W.w) (pairC V.z W.z) (pairC V.r W.r) :=
  ⟨pair_deriv V.dv W.dv, pair_deriv V.du W.du, pair_deriv V.dw W.dw,
    pair_deriv V.dz W.dz, pair_cont V.cr W.cr⟩

def fluxD (a b : ℝ → ℂ) (x : ℝ) := jacVd x * a x + jacV x * b x

theorem fluxD_deriv {a b : ℝ → ℂ} (d : ∀ x, HasDerivAt a (b x) x) (x : ℝ) :
    HasDerivAt (fun y => jacV y * a y) (fluxD a b x) x :=
  (jacV_deriv x).mul (d x)

theorem fluxD_cont {a b : ℝ → ℂ} (h : Continuous a) (j : Continuous b) :
    Continuous (fluxD a b) :=
  (jacVd_cont.mul h).add (jacV_smooth.smooth.continuous.mul j)

theorem jet_image (V W : Jet) (x : ℝ) :
    Jet.image V W x = pairC V.r W.r x +
      (fluxD (pairC V.u W.u) (pairC V.w W.w) x + jacU x * Jet.value V W x) := by
  simp only [Jet.image,Jet.value,fluxD,jacV,jacVd,jacU,pair_expr,Jet.J]
  push_cast
  ring

end Frequency

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Frequency.jet_chain
#print axioms MigrationGeometry.Carrier.Frequency.jet_image
