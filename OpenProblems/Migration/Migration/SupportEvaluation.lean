import Migration.SupportPolynomial
import Migration.InitialMeanRealization

noncomputable section
namespace MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Support

def evalAt (k:ℤ) (p:Pair) (x:ℝ) := carrier k x*pairValue p x
theorem eval_zero {p:Pair} (h:p.1.poly=0 ∧ p.2.poly=0) (k:ℤ) (x:ℝ) :
    evalAt k p x=0 := by simp [evalAt,pairValue,Expr.value,h.1,h.2]
theorem eval_add (k:ℤ) (p q:Pair) (x:ℝ) :
    evalAt k (pairAdd p q) x=evalAt k p x+evalAt k q x := by simp [evalAt,mul_add]
theorem eval_neg (k:ℤ) (p:Pair) (x:ℝ) : evalAt k (pairNeg p) x= -evalAt k p x := by simp [evalAt]
theorem eval_mul {k i j:ℤ} (eq:k=i+j) (p q:Pair) (x:ℝ) :
    evalAt k (pairMul p q) x=evalAt i p x*evalAt j q x := by
  rw [eq];simp only [evalAt,carrier_add,value_pairMul];ring
theorem eval_scale (k:ℤ) (s:ℤ) (p:Pair) (x:ℝ) :
    evalAt k (pairScale s p) x=(s:ℂ)*evalAt k p x := by simp only [evalAt,value_pairScale];ring
theorem eval_shift {k j:ℤ} {n:ℕ} (eq:k+n=j) (p:Pair) (x:ℝ) :
    evalAt k (pairShift n p) x=evalAt j p x := by rw [←eq];simp [evalAt,carrier_add,mul_assoc]
theorem eval_scalar (s:ℤ) (x:ℝ) : evalAt 0 (pairScalar s) x=(s:ℂ) := by simp [evalAt]
theorem eval_asPair (k:ℤ) (t:Table) (x:ℝ) : evalAt k (asPair t) x=t.signal k x :=
  Table.asPair_value k t x
theorem eval_derivative (m:ℕ) (t:Table) (x:ℝ) :
    evalAt (-(m:ℤ)) (angularDerivative m t) x=t.dsignal (-(m:ℤ)) x :=
  Table.derivative_value m t x
theorem eval_derivative_3584 (t:Table) (x:ℝ) :
    evalAt (-3584) (angularDerivative 3584 t) x=t.dsignal (-3584) x :=
  eval_derivative 3584 t x
theorem eval_source (x:ℝ) : evalAt (-500) (angleSymbol referenceModes) x=
    (2:ℂ)^115*Complex.I*((deriv initialAngle x:ℝ):ℂ) := symbol_is_angle x
theorem eval_fourI (x:ℝ) : evalAt 0 (.scalar 0,.scalar 4) x=4*Complex.I := by simp [evalAt,pairValue]

def tangent := trialPrimitive 3584 52 tanTable
def H := trialPrimitive 3584 52 heightTable
def G := trialPrimitive 1536 52 squareTable
def height (x:ℝ) := (H x).re
def squareRoot (x:ℝ) := (G x).re

theorem tangent_defect (idn:tanPolynomial.1.poly=0 ∧ tanPolynomial.2.poly=0) (x:ℝ) :
    deriv tangent x-Complex.I*((deriv initialAngle x:ℝ):ℂ)*tangent x=
      tanRes.signal (-4084) x/(2:ℂ)^167 := by
  have h:=eval_zero idn (-4084) x
  simp only [tanPolynomial,eval_add,eval_neg,
    eval_shift (show (-4084:ℤ)+(500:ℕ)= -3584 by decide),eval_scale,
    eval_mul (show (-4084:ℤ)= -500+ -3584 by decide),eval_source,eval_asPair,
    eval_derivative_3584,Int.cast_pow,Int.cast_ofNat] at h
  rw [tangent,(trial_deriv ..).deriv,trialPrimitive]
  linear_combination h/(2:ℂ)^167

theorem height_defect_raw (idn:heightPolynomial.1.poly=0 ∧ heightPolynomial.2.poly=0) (x:ℝ) :
    deriv H x+4*Complex.I*(tangent x-conjTable.signal (-3584) x/(2:ℂ)^52)=
      heightRes.signal (-3584) x/(2:ℂ)^52 := by
  have h:=eval_zero idn (-3584) x
  simp only [heightPolynomial,eval_add,eval_neg,
    eval_mul (show (-3584:ℤ)=0+ -3584 by decide),eval_fourI,eval_asPair,eval_derivative_3584] at h
  rw [H,(trial_deriv ..).deriv,tangent,trialPrimitive]
  linear_combination h/(2:ℂ)^52

theorem square_defect_raw (idn:squarePolynomial.1.poly=0 ∧ squarePolynomial.2.poly=0) (x:ℝ) :
    223/1000-H x-(G x)^2=squareRes.signal (-3584) x/(1000*(2:ℂ)^104) := by
  have h:=eval_zero idn (-3584) x
  simp only [squarePolynomial,eval_add,eval_neg,eval_shift (show (-3584:ℤ)+(3584:ℕ)=0 by decide),
    eval_shift (show (-3584:ℤ)+(512:ℕ)= -3072 by decide),eval_mul (show (-3072:ℤ)= -1536+ -1536 by decide),
    eval_scalar,eval_scale,eval_asPair,Int.cast_mul,Int.cast_pow,Int.cast_ofNat] at h
  rw [H,G,trialPrimitive,trialPrimitive]
  linear_combination h/(1000*(2:ℂ)^104)

end MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Support
