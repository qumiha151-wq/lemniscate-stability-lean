import Migration.GaugeMetric

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
open PhysicalModes GeometricRate Flow ProjectedAngle Evolution HeightWeight HeatBudget
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

open ExactInitial.FourthChain

/-- Chain rule in real and imaginary parts of the reciprocal tangent.
Only the second and third coefficient vanish when the curve closes. -/
def closedJet (A S M u v w : ℝ) : ℝ :=
  M^3*((1+A)*w + S*(7+10*A)*u*v +
    ((9+15*A)*S^2 - A*(1+A)*(2+3*A))*u^3)

namespace Gauge
variable {f L : ℝ → ℝ} {g : ℂ} {m : ℝ} (h : Gauge f L g m)
include h

theorem jets (x : ℝ) :
    ∃ a b d : ℝ, |a| ≤ 2/10^18 ∧ |b| ≤ 2/10^18 ∧ |d-1| ≤ 4/10^18 ∧
      iteratedDeriv 1 ((corrected g ∘ f) ∘ L) x = (1+a)*d*iteratedDeriv 1 f (L x) ∧
      iteratedDeriv 3 ((corrected g ∘ f) ∘ L) x = closedJet a b d
        (iteratedDeriv 1 f (L x)) (iteratedDeriv 2 f (L x)) (iteratedDeriv 3 f (L x)) := by
  let p := f ∘ L
  let k := reciprocal g
  let A := fun z => (k (p z)).re-1
  let S := fun z => (k (p z)).im
  let M := fun z => inverseDensity m g (p z)
  let U := iteratedDeriv 1 f ∘ L
  let V := iteratedDeriv 2 f ∘ L
  let W := iteratedDeriv 3 f ∘ L
  let Y := fun _ : ℝ => (0 : ℝ)
  have dl (z : ℝ) : HasDerivAt L (M z) z := h.density z
  have dp (z : ℝ) : HasDerivAt p (U z*M z) z := by
    simp only [U,Function.comp_apply,iteratedDeriv_one]
    exact (h.smooth.differentiable (by simp) _).hasDerivAt.comp z (dl z)
  have dk (t : ℝ) : HasDerivAt k (-Complex.I*k t*(k t-1)) t :=
    reciprocal_derivative h.small t
  have dA (x : ℝ) : HasDerivAt A (S x*M x*U x+2*A x*S x*M x*U x) x := by
    apply (((Complex.reCLM.hasFDerivAt.comp_hasDerivAt (p x) (dk _)).sub_const 1).comp x (dp x)).congr_deriv
    simp [A,S,Complex.mul_re,Complex.mul_im]
    ring
  have dS (x : ℝ) : HasDerivAt S (S x^2*M x*U x+(-1)*A x*M x*U x+(-1)*A x^2*M x*U x) x := by
    apply ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt (p x) (dk _)).comp x (dp x)).congr_deriv
    simp [A,S,Complex.mul_re,Complex.mul_im]
    ring
  have dM (x : ℝ) : HasDerivAt M (S x*M x^2*U x) x := by
    apply ((inverseDensity_derivative h.small m _).comp x (dp x)).congr_deriv
    dsimp only [M,S,k]
    ring
  have dU (x : ℝ) : HasDerivAt U (M x*V x) x := by
    exact ((diff_jet h.smooth 1 (L x)).comp x (dl x)).congr_deriv (mul_comm ..)
  have dV (x : ℝ) : HasDerivAt V (M x*W x) x := by
    exact ((diff_jet h.smooth 2 (L x)).comp x (dl x)).congr_deriv (mul_comm ..)
  have j1 (x : ℝ) : HasDerivAt ((corrected g ∘ f) ∘ L) (jet1 A S M U V W Y x) x := by
    apply ((corrected_derivative h.small _).comp x (dp x)).congr_deriv
    dsimp only [A,k,jet1]
    ring
  have j2 := dJet1 A S M U V W Y dA dM dU
  have j3 := dJet2 A S M U V W Y dA dS dM dU dV
  have near : ‖k (p x)-1‖ ≤ 2/10^18 := by
    apply (reciprocal_offset h.small _).trans
    apply (div_le_iff₀ (sub_pos.mpr h.small)).mpr
    linarith only [h.tiny]
  refine ⟨A x,S x,M x,?_,?_,h.close x,?_,?_⟩
  · simpa [A] using (Complex.abs_re_le_norm (k (p x)-1)).trans near
  · simpa [S] using (Complex.abs_im_le_norm (k (p x)-1)).trans near
  · rw [iteratedDeriv_one,(j1 x).deriv]
    dsimp only [jet1,U,Function.comp_apply]
    ring
  · rw [show (3:ℕ) = 1+1+1 by decide,iteratedDeriv_succ,iteratedDeriv_succ,
      iteratedDeriv_one,show deriv ((corrected g ∘ f) ∘ L) = _ from funext (fun z => (j1 z).deriv),
      show deriv (jet1 A S M U V W Y) = _ from funext (fun z => (j2 z).deriv),(j3 x).deriv]
    change _ = closedJet (A x) (S x) (M x) (U x) (V x) (W x)
    unfold jet3 closedJet
    ring
end Gauge

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.Gauge.jets
