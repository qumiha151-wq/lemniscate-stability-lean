import Migration.Carrier.Frequency.FourthMode

/-! # The exact off-diagonal row for variable coefficients in divergence form -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Frequency
variable {ξ μ : ℝ} {n l : ℤ} {f g h : ℝ → ℂ}
variable {u v r t a b c : ℝ → ℂ}

theorem divergence_entry (U V z : ℤ → ℂ) (ξ : ℝ) (n l : ℤ) :
    entry U V ξ n l * z (n-l) = U l * z (n-l) +
      symbol ξ n * Complex.I * (V l * (symbol ξ (n-l)*Complex.I*z (n-l))) := by
  unfold entry
  linear_combination -symbol ξ n * symbol ξ (n-l) * V l * z (n-l) * Complex.I_sq

theorem Chain.off_diagonal (h : Chain f a b c r) (q : Twisted ξ f)
    (w : SmoothCell u) (y : SmoothCell v)
    (d : ∀ x, HasDerivAt (fun x => v x*a x) (t x) x) (j : Continuous t) (n : ℤ) :
    HasSum (fun l => entry (cf 0 u) (cf 0 v) ξ n l * cf ξ f (n-l))
      (cf ξ (fun x => t x + u x*f x) n) := by
  have s := w.product (cont_der h.d0) ξ n
  have e := (y.product (cont_der h.d1) ξ n).mul_left (symbol ξ n * Complex.I)
  rw [cf_add (g := fun x => u x*f x) ξ n j (w.smooth.continuous.mul (cont_der h.d0)),
    cf_deriv ((q.derivative h.d0).multiply y.cyc) d j,add_comm]
  apply (s.add e).congr_fun
  intro l
  rw [cf_deriv q h.d0 (cont_der h.d1),divergence_entry]

end Frequency

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Frequency.Chain.off_diagonal
