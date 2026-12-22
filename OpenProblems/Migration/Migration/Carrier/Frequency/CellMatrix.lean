import Migration.Carrier.Frequency.DivergenceMode

/-! # A classical fourth-order cell eigenfunction satisfies the uniform Fourier matrix estimates -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Frequency
variable {ξ μ : ℝ} {n l : ℤ} {f g h : ℝ → ℂ}
variable {u v r t a b c : ℝ → ℂ}

theorem Chain.eigen_row (h : Chain f a b c r) (q : Twisted ξ f)
    (w : SmoothCell u) (y : SmoothCell v)
    (d : ∀ x, HasDerivAt (fun x => v x*a x) (t x) x) (j : Continuous t)
    (e : ∀ x, r x + (t x + u x*f x) = μ * f x) (n : ℤ) :
    HasSum (fun l => entry (cf 0 u) (cf 0 v) ξ n l * cf ξ f (n-l))
      (((μ - freq ξ n ^ 4 : ℝ) : ℂ) * cf ξ f n) := by
  have k : Continuous (fun x => t x + u x*f x) :=
    j.add (w.smooth.continuous.mul (cont_der h.d0))
  have p := cf_add ξ n h.cr k
  rw [show (fun x => r x+(t x+u x*f x)) = fun x => μ * f x from funext e,
    cf_const_mul,h.quartic q] at p
  rw [Complex.ofReal_sub,sub_mul,p,add_sub_cancel_left]
  exact h.off_diagonal q w y d j n

structure CellEigen (u v : ℝ → ℂ) (ξ μ : ℝ) (f : ℝ → ℂ) : Prop where
  twist : Twisted ξ f
  equation : ∃ a b c r t, Chain f a b c r ∧
    (∀ x, HasDerivAt (fun x => v x*a x) (t x) x) ∧ Continuous t ∧
    ∀ x, r x + (t x + u x*f x) = μ * f x

theorem CellEigen.matrix (e : CellEigen u v ξ μ f) (w : SmoothCell u) (y : SmoothCell v) :
    MatrixEq (cf 0 u) (cf 0 v) ξ μ (cf ξ f) := by
  obtain ⟨a,b,c,r,t,h,d,j,k⟩ := e.equation
  exact fun n _ => h.eigen_row e.twist w y d j k n

theorem CellEigen.envelope (e : CellEigen u v ξ μ f) (w : SmoothCell u) (y : SmoothCell v)
    (b : UnitMass (cf ξ f)) :
    Envelope (major (cf 0 u) (cf 0 v)) ξ μ (fun n => ‖cf ξ f n‖) :=
  (e.matrix w y).envelope (major_rapid w.fast y.fast) b

end Frequency

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Frequency.Chain.eigen_row
#print axioms MigrationGeometry.Carrier.Frequency.CellEigen.matrix
#print axioms MigrationGeometry.Carrier.Frequency.CellEigen.envelope
