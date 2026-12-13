import Migration.ScalarIntegrals
import Migration.InitialMeanFast
import Migration.SupportRows

noncomputable section
open MeasureTheory Polynomial
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
open PhysicalModes ExactInitial.Packed
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

private theorem carrier_meanX (k : ℤ) :
    meanX (carrier k) = if k = 0 then 1 else 0 := by
  simpa only [ExactInitial.average,meanX,Complex.real_smul,Complex.ofReal_inv,div_eq_inv_mul]
    using Support.carrier_mean k

private theorem carrier_ct (k : ℤ) : Continuous (carrier k) :=
  continuous_iff_continuousAt.mpr fun x => (carrier_deriv k x).continuousAt

private theorem polynomial_cont (p : Polynomial ℤ) :
    Continuous (fun x => aeval (carrier 1 x) p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | monomial m a =>
    simp only [aeval_monomial]
    exact continuous_const.mul ((carrier_ct 1).pow m)

theorem pair_cont (p : Pair) : Continuous (pairValue p) :=
  (polynomial_cont p.1.poly).add ((polynomial_cont p.2.poly).mul continuous_const)

private theorem polynomial_coeff (p : Polynomial ℤ) (n : ℕ) :
    meanX (fun x => carrier (-(n:ℤ)) x * aeval (carrier 1 x) p) = (p.coeff n : ℂ) := by
  have c (r : Polynomial ℤ) :
      Continuous (fun x => carrier (-(n:ℤ)) x * aeval (carrier 1 x) r) :=
    (carrier_ct _).mul (polynomial_cont r)
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add,mul_add,coeff_add,Int.cast_add]
    rw [← hp,← hq]
    unfold meanX
    rw [intervalIntegral.integral_add ((c p).intervalIntegrable ..) ((c q).intervalIntegrable ..),
      add_div]
  | monomial m a =>
    have eq (x : ℝ) :
        carrier (-(n:ℤ)) x * aeval (carrier 1 x) (monomial m a) =
          (a:ℂ) * carrier (-(n:ℤ)+m) x := by
      rw [aeval_monomial,carrier_add,carrier_nat,show algebraMap ℤ ℂ a = (a:ℂ) from rfl]
      ring
    simp_rw [eq]
    rw [meanX,intervalIntegral.integral_const_mul,mul_div_assoc,← meanX,carrier_meanX,coeff_monomial]
    by_cases e : m = n
    · simp [e]
    · simp [e,show -(n:ℤ)+m ≠ 0 by omega]

/-- Multiplication by the negative carrier moves coefficient n to the
constant mode of an arbitrary pair of integer polynomial expressions. -/
theorem pair_coeff (p : Pair) (n : ℕ) :
    meanX (fun x => carrier (-(n:ℤ)) x * pairValue p x) =
      (p.1.poly.coeff n : ℂ) + (p.2.poly.coeff n : ℂ)*Complex.I := by
  let F := fun (u : Polynomial ℤ) (x : ℝ) => carrier (-(n:ℤ)) x * aeval (carrier 1 x) u
  have c (u : Polynomial ℤ) : Continuous (F u) := (carrier_ct _).mul (polynomial_cont u)
  have e (x : ℝ) : carrier (-(n:ℤ)) x * pairValue p x = F p.1.poly x + F p.2.poly x * Complex.I := by
    rw [pairValue,Expr.value,Expr.value,mul_add,← mul_assoc]
  have d : Continuous (fun x => F p.2.poly x * Complex.I) := (c _).mul continuous_const
  simp_rw [e]
  rw [meanX,intervalIntegral.integral_add ((c p.1.poly).intervalIntegrable ..)
    (d.intervalIntegrable ..),intervalIntegral.integral_mul_const,add_div,mul_div_right_comm]
  change meanX (F p.1.poly) + meanX (F p.2.poly)*Complex.I = _
  exact congrArg₂ (· + ·) (polynomial_coeff p.1.poly n)
    (congrArg (· * Complex.I) (polynomial_coeff p.2.poly n))

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.pair_cont
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.pair_coeff

