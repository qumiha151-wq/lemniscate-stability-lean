import Migration.Carrier.Frequency.Multiplier

/-! # A fourth-order chain and the diagonal part of its cell equation -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Frequency
variable {ξ μ : ℝ} {n l : ℤ} {f g h : ℝ → ℂ}
variable {u v r t a b c : ℝ → ℂ}

structure Chain (f a b c r : ℝ → ℂ) : Prop where
  d0 : ∀ x, HasDerivAt f (a x) x
  d1 : ∀ x, HasDerivAt a (b x) x
  d2 : ∀ x, HasDerivAt b (c x) x
  d3 : ∀ x, HasDerivAt c (r x) x
  cr : Continuous r

theorem cont_der (d : ∀ x, HasDerivAt f (a x) x) : Continuous f :=
  continuous_iff_continuousAt.mpr fun x => (d x).continuousAt

theorem phase_quartic (ξ : ℝ) (n : ℤ) :
    (symbol ξ n * Complex.I)^4 = ((freq ξ n ^ 4 : ℝ) : ℂ) := by
  rw [mul_pow,Complex.I_pow_four,mul_one,freq,show 4 = 2*2 from rfl,pow_mul (|_|),
    sq_abs,← pow_mul,Complex.ofReal_pow]
  rfl

theorem Chain.quartic (h : Chain f a b c r) (q : Twisted ξ f) (n : ℤ) :
    cf ξ r n = ((freq ξ n ^ 4 : ℝ) : ℂ) * cf ξ f n := by
  have qa := q.derivative h.d0
  have qb := qa.derivative h.d1
  have qc := qb.derivative h.d2
  rw [cf_deriv qc h.d3 h.cr, cf_deriv qb h.d2 (cont_der h.d3),
    cf_deriv qa h.d1 (cont_der h.d2), cf_deriv q h.d0 (cont_der h.d1),
    ← phase_quartic]
  ring

theorem Twisted.multiply (q : Twisted ξ f) (p : Cyclic v) :
    Twisted ξ (fun x => v x*f x) := by
  intro x
  dsimp only
  rw [q x,show v (x+2*π) = v x from p x,mul_left_comm]

end Frequency

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Frequency.Chain.quartic
#print axioms MigrationGeometry.Carrier.Frequency.Twisted.multiply
