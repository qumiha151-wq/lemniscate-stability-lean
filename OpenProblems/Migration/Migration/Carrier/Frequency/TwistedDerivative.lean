import Migration.Carrier.Frequency.CellCoefficient

/-! # Integration by parts with a matched Floquet multiplier, including zero frequency -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Frequency
variable {ξ μ : ℝ} {n l : ℤ} {f g h : ℝ → ℂ}

theorem test_deriv (ξ : ℝ) (n : ℤ) (x : ℝ) :
    HasDerivAt (fun y => conj (mode ξ n y))
      (-(symbol ξ n * Complex.I)*conj (mode ξ n x)) x := by
  simp only [mode,tone_conj]
  simpa only [Complex.ofReal_neg,neg_mul,symbol] using tone_deriv (-(n+ξ)) x

theorem Twisted.ends (a : Twisted ξ f) (n : ℤ) :
    conj (mode ξ n (2*π)) * f (2*π) = conj (mode ξ n 0)*f 0 := by
  have t := a 0
  rw [zero_add] at t
  rw [mode_cycle,t,← mul_assoc,phase_unit]
  simp [mode,tone]

theorem Twisted.derivative (a : Twisted ξ f) (d : ∀ x, HasDerivAt f (g x) x) :
    Twisted ξ g := by
  intro x
  have u := (d (x+2*π)).comp_add_const x (2*π)
  have e : (fun y => f (y+2*π)) = fun y => phase ξ * f y := funext a
  rw [e] at u
  exact u.unique ((d x).const_mul _)

theorem cf_deriv (a : Twisted ξ f) (d : ∀ x, HasDerivAt f (g x) x)
    (c : Continuous g) (n : ℤ) :
    cf ξ g n = symbol ξ n * Complex.I * cf ξ f n := by
  let r := symbol ξ n * Complex.I
  have e : Continuous f := continuous_iff_continuousAt.mpr fun x => (d x).continuousAt
  have t (x : ℝ) : HasDerivAt (fun y => conj (mode ξ n y)*f y)
      (-r*(conj (mode ξ n x)*f x)+conj (mode ξ n x)*g x) x := by
    rw [← mul_assoc]
    exact (test_deriv ξ n x).mul (d x)
  have j : Continuous (fun x => -r * (conj (mode ξ n x) * f x)) := (continuous_const (y := -r)).mul (test_cont ξ n e)
  have k := test_cont ξ n c
  have v := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => t x) ((j.add k).intervalIntegrable 0 (2*π))
  rw [a.ends,sub_self,intervalIntegral.integral_add
    (j.intervalIntegrable ..) (k.intervalIntegrable ..),intervalIntegral.integral_const_mul] at v
  unfold cf avg
  rw [eq_neg_of_add_eq_zero_right v,neg_mul,neg_neg,mul_left_comm]

end Frequency

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Frequency.Twisted.derivative
#print axioms MigrationGeometry.Carrier.Frequency.cf_deriv
