import Migration.Carrier.Frequency.SeriesCoefficients

/-! # The infinite matrix equation implies the original pointwise differential equation -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Frequency
variable {ξ μ : ℝ} {n l : ℤ} {f g h : ℝ → ℂ}
variable {u v r t a b c : ℝ → ℂ}

theorem Twisted.add (d : Twisted ξ f) (e : Twisted ξ g) :
    Twisted ξ (fun x => f x+g x) := by
  intro x
  simp only [d x,e x,mul_add]

theorem Twisted.scale (d : Twisted ξ f) (z : ℂ) : Twisted ξ (fun x => z*f x) :=
  d.multiply (v := fun _ => z) (fun _ => rfl)

theorem Chain.eigen_of_row (h : Chain f a b c r) (q : Twisted ξ f)
    (w : SmoothCell u) (y : SmoothCell v)
    (d : ∀ x, HasDerivAt (fun x => v x*a x) (t x) x) (j : Continuous t)
    (e : EigenRow (cf 0 u) (cf 0 v) ξ μ (cf ξ f)) :
    ∀ x, r x + (t x + u x*f x) = μ * f x := by
  have qa := q.derivative h.d0
  have qr := ((qa.derivative h.d1).derivative h.d2).derivative h.d3
  have qt := (qa.multiply y.cyc).derivative d
  have p := qr.add (qt.add (q.multiply w.cyc))
  have k : Continuous (fun x => t x + u x*f x) :=
    j.add (w.smooth.continuous.mul (cont_der h.d0))
  have cfEq (n : ℤ) : cf ξ (fun x => r x+(t x+u x*f x)) n =
      cf ξ (fun x => μ * f x) n := by
    rw [cf_add ξ n h.cr k,cf_const_mul,h.quartic q n,
      (h.off_diagonal q w y d j n).unique (e n),Complex.ofReal_sub,sub_mul,
      add_sub_cancel]
  have z := unique_cf p (h.cr.add k) (q.scale μ)
    (continuous_const.mul (cont_der h.d0)) cfEq
  exact congrFun z

theorem row_to_eigen {z : ℤ → ℂ} (s : Fast z) (h : |ξ| ≤ 1)
    (w : SmoothCell u) (y : SmoothCell v)
    (e : EigenRow (cf 0 u) (cf 0 v) ξ μ z) : CellEigen u v ξ μ (series ξ z) := by
  obtain ⟨a,b,c,r,f⟩ := s.chain h
  have p := s.twist ξ
  have t := contDiff_infty_iff_deriv.mp y.smooth
  let j := fun x => deriv v x*a x + v x*b x
  have dj (x) : HasDerivAt (fun x => v x*a x) (j x) x :=
    (t.1 x).hasDerivAt.mul (f.d1 x)
  have cj : Continuous j := (t.2.continuous.mul (cont_der f.d1)).add
    (y.smooth.continuous.mul (cont_der f.d2))
  exact ⟨p,a,b,c,r,j,f,dj,cj,f.eigen_of_row p w y dj cj (by rw [s.coeff]; exact e)⟩

end Frequency

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Frequency.Chain.eigen_of_row
#print axioms MigrationGeometry.Carrier.Frequency.row_to_eigen
