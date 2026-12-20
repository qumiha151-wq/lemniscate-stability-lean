import SolitonClassification.Gap.InvariantGap

/-! # Tangent closure supplies the angle condition for any unit Frenet curve -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
open Branch
namespace Selected
open SlowStress
namespace Gap

theorem closed_quantization (y : ClosedUnitFrenetCurve) :
    ∃ m : ℤ, (∫ s in (0:ℝ)..y.period, y.k s)=m*(2*π) := by
  let T (t : ℝ) := coord (y.tx t) (y.ty t)
  have c : Continuous y.k := continuous_iff_continuousAt.mpr fun t => (y.dk t).continuousAt
  have v (t : ℝ) : HasDerivAt T ((y.k t:ℂ)*Complex.I*T t) t := by
    apply ((y.dtx t).ofReal_comp.add ((y.dty t).ofReal_comp.mul_const Complex.I)).congr_deriv
    unfold T
    apply Complex.ext <;> simp [coord]
  let g t := T t/spin (cumulative y.k t)
  have d (t : ℝ) : HasDerivAt g 0 t := by
    have e := (((cumulative_d c t).ofReal_comp).mul_const Complex.I).cexp
    apply ((v t).div e (Complex.exp_ne_zero _)).congr_deriv
    rw [show (y.k t:ℂ)*Complex.I*T t*Complex.exp _-
          T t*(Complex.exp _*((y.k t:ℂ)*Complex.I))=0 by ring,zero_div]
  have k := is_const_of_deriv_eq_zero (fun x => (d x).differentiableAt)
    (fun x => (d x).deriv) y.period 0
  have p : T y.period=T 0 := by
    have i := y.periodic_tx 0
    have j := y.periodic_ty 0
    rw [zero_add] at i j
    rw [show T y.period=coord (y.tx y.period) (y.ty y.period) from rfl,i,j]
  have e : T 0≠0 := by
    intro h
    have w : ‖T 0‖^2=1 := (coord_norm ..).trans (y.unit 0)
    simp [h] at w
  have j : g 0=T 0 := by simp [g,cumulative,spin_zero]
  rw [j] at k
  have m := (div_eq_iff (Complex.exp_ne_zero _)).mp k
  rw [p] at m
  apply spin_integral.mp
  exact mul_left_cancel₀ e (m.symm.trans (mul_one _).symm)

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.closed_quantization
