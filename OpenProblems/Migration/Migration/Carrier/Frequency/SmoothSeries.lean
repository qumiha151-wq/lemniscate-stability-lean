import Migration.Carrier.Frequency.ModeSeries

/-! # All derivatives of the Floquet series are obtained by multiplying the coefficients -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Frequency
variable {ξ : ℝ} {z : ℤ → ℂ} {n : ℤ}

theorem Fast.derivative (s : Fast z) (h : |ξ| ≤ 1) (x : ℝ) :
    HasDerivAt (series ξ z) (series ξ (nextCoeff ξ z) x) x := by
  apply series_derivative (F := fun n y => z n * mode ξ n y)
    (G := fun n y => nextCoeff ξ z n * mode ξ n y)
    (s.sum ξ) ((s.next h).sum ξ) _ (fun n => continuous_const.mul (mode_cont ξ n))
    (fun n y => (term_norm ξ (nextCoeff ξ z) n y).le) (s.next h).summable_norm
  intro n y
  apply ((mode_deriv ξ n y).const_mul (z n)).congr_deriv
  unfold nextCoeff
  ring

theorem Fast.smooth (s : Fast z) (h : |ξ| ≤ 1) : ContDiff ℝ ∞ (series ξ z) := by
  apply contDiff_infty.mpr
  intro k
  induction k generalizing z with
  | zero => exact contDiff_zero.mpr (s.continuous ξ)
  | succ k ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_deriv]
    refine ⟨fun x => (s.derivative h x).differentiableAt,by simp,?_⟩
    rw [show deriv (series ξ z) = series ξ (nextCoeff ξ z) from
      funext fun x => (s.derivative h x).deriv]
    exact ih (s.next h)

theorem Fast.chain (s : Fast z) (h : |ξ| ≤ 1) :
    ∃ a b c r, Chain (series ξ z) a b c r := by
  have y := s.next h
  have w := y.next h
  have t := w.next h
  exact ⟨_,_,_,_,s.derivative h,y.derivative h,w.derivative h,t.derivative h,
    (t.next h).continuous ξ⟩

end Frequency

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Frequency.Fast.derivative
#print axioms MigrationGeometry.Carrier.Frequency.Fast.smooth
#print axioms MigrationGeometry.Carrier.Frequency.Fast.chain
