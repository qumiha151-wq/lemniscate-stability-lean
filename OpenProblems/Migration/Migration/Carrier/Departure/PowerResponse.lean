import Migration.Carrier.Departure.PowerInverse
import Migration.Carrier.CellFourier.RealJacobi

/-! # The uniform resolvent solves the real Jacobi equation on the stationary wave -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Departure

section

open Frequency Evolution Evolution.Frozen LongPeriod CellFourier
variable {j m k : ℕ} {f g : ℤ → ℂ} (s : OrderSum wt j f)
  (x : ℝ)

def instant : Icc (0:ℝ) 0 := ⟨0,le_rfl,le_rfl⟩
def stripe (f : ℤ → ℂ) (n : ℤ) : Paths 0 0 := ContinuousMap.const _ (f n)
def field (f : ℤ → ℂ) := series 0 f
def jet (k : ℕ) (f : ℤ → ℂ) := scalarTerm 1 k f

theorem unit_weight : LongPeriod.weight 1 = wt := by
  funext n
  simp [LongPeriod.weight,wt,waveNo]

theorem stripe_norm (f : ℤ → ℂ) (n : ℤ) : ‖stripe f n‖ = ‖f n‖ :=
  le_antisymm (path_bound (norm_nonneg _) (fun _ => le_rfl))
    ((stripe f n).norm_coe_le_norm instant)

theorem stripe_order (s : OrderSum wt j f) : OrderSum (LongPeriod.weight 1) j (stripe f) := by
  simpa only [OrderSum,unit_weight,stripe_norm] using s

theorem stripe_size (j : ℕ) (f : ℤ → ℂ) : orderNorm (LongPeriod.weight 1) j (stripe f) = orderNorm wt j f := by
  simp only [orderNorm,unit_weight,stripe_norm]

theorem stripe_value (f : ℤ → ℂ) (τ : Icc (0:ℝ) 0) : value 1 (stripe f) τ x = field f x := by
  simp only [value,field,series,Frequency.mode,waveNo,Int.cast_one,div_one,add_zero]
  rfl

theorem jet_stripe (k : ℕ) (f : ℤ → ℂ) :
    scalarTerm 1 k (stripe f) = stripe (jet k f) := by
  funext n
  ext t
  rfl

theorem jet_zero (f : ℤ → ℂ) : jet 0 f = f := by
  funext n
  simp [jet,scalarTerm]

theorem jet_size (h : k ≤ 4) (s : OrderSum wt (j+4) f) :
    OrderSum wt j (jet k f) ∧ orderNorm wt j (jet k f) ≤ orderNorm wt (j+4) f := by
  rw [← unit_weight] at s ⊢
  exact scalar_bound h s

end

/-! ## From scalar coefficients to the original divergence-form Jacobi equation -/

section

open Frequency Evolution Evolution.Frozen LongPeriod CellFourier
variable {j m k : ℕ} {f g : ℤ → ℂ} (s : OrderSum wt j f)
  (x : ℝ)

include s in
theorem stripe_physical : physical 1 (stripe f) = stripe (jacobi 0 f) := by
  funext n
  have t := cell_row_sum (show OrderSum wt j (stripe f) from
    (by rw [← unit_weight]; exact stripe_order s)) 0 n
  have v : physical 1 (stripe f) n = jacobi 0 (stripe f) n := by
    simpa only [physical,waveNo,Int.cast_one,div_one,one_mul,add_zero] using t.tsum_eq
  rw [v]
  apply ContinuousMap.ext
  intro τ
  have h := (ContinuousMap.evalCLM ℂ τ).hasSum t
  exact (h.unique (cell_row_sum s 0 n))

def expression (f : ℤ → ℂ) (x : ℝ) : ℂ :=
  field (jet 4 f) x + field f x * jacU x + field (jet 2 f) x * jacV x +
    field (jet 1 f) x * jacVd x

theorem jacobi_field (h : OrderSum wt (j+4) f) : field (jacobi 0 f) x = expression f x := by
  have p := jacobi_value instant x (by decide : (0:ℤ) < 1) (stripe_order h)
  rw [stripe_physical h] at p
  simpa only [jacValue,jet_stripe,stripe_value,expression] using p

theorem jacobi_order (h : OrderSum wt (j+4) f) : OrderSum wt j (jacobi 0 f) := by
  obtain ⟨D⟩ := jacobi_basis zero_band
  exact (jacobi_bound D zero_band h).2.1

include s

theorem field_sum : HasSum (fun n => f n * Frequency.mode 0 n x) (field f x) :=
  (Summable.of_norm_bounded (abs_total wt_one s) (fun n => (term_norm 0 f n x).le)).hasSum

theorem field_continuous : Continuous (field f) :=
  continuous_tsum (fun n => continuous_const.mul (mode_cont 0 n))
    (abs_total wt_one s) (fun n x => (term_norm 0 f n x).le)

theorem field_period : Function.Periodic (field f) (2*π) := by
  intro y
  apply (field_sum s _).unique
  exact (field_sum s y).congr_fun fun n => by rw [cyclic_zero.mp (mode_twist 0 n) y]

theorem field_size : ‖field f x‖ ≤ orderNorm wt j f := by
  rw [← stripe_value x f instant,← stripe_size]
  exact value_bound instant x (stripe_order s)

end

/-! ## Four spatial derivatives and real Jacobi jets of finite-order Fourier series -/

section

open Frequency Evolution Evolution.Frozen LongPeriod CellFourier
variable {j m k : ℕ} {f g : ℤ → ℂ} (s : OrderSum wt j f)
  (x : ℝ)

theorem jet_succ (k : ℕ) (f : ℤ → ℂ) : jet (k+1) f = nextCoeff 0 (jet k f) := by
  funext n
  simp only [jet,scalarTerm,TwoModes.symbolN,waveNo,Int.cast_one,div_one,nextCoeff,symbol,
    add_zero,smul_eq_mul,pow_succ']
  ring

theorem jet_deriv (c : OrderSum wt (j+4) f) (r : k < 4) :
    HasDerivAt (field (jet k f)) (field (jet (k+1) f) x) x := by
  have u := (jet_size r.le c).1
  have v := (jet_size r c).1
  apply series_derivative (F:=fun n y => jet k f n * Frequency.mode 0 n y)
    (G:=fun n y => jet (k+1) f n * Frequency.mode 0 n y)
    (field_sum u) (field_sum v) _ (fun n => continuous_const.mul (mode_cont 0 n))
    (fun n y => (term_norm 0 (jet (k+1) f) n y).le) (abs_total wt_one v)
  intro n y
  refine ((mode_deriv 0 n y).const_mul _).congr_deriv ?_
  rw [jet_succ,nextCoeff]
  ring

def realPart (f : ℤ → ℂ) (x : ℝ) := (field f x).re

theorem real_deriv (c : OrderSum wt (j+4) f) (r : k < 4) :
    HasDerivAt (realPart (jet k f)) (realPart (jet (k+1) f) x) x :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (jet_deriv x c r)

def realJet (c : OrderSum wt (j+4) f) : Jet where
  v := realPart f
  u := realPart (jet 1 f)
  w := realPart (jet 2 f)
  z := realPart (jet 3 f)
  r := realPart (jet 4 f)
  dv x := by simpa only [jet_zero] using real_deriv x c (k:=0) (by decide)
  du x := real_deriv x c (k:=1) (by decide)
  dw x := real_deriv x c (k:=2) (by decide)
  dz x := real_deriv x c (k:=3) (by decide)
  cr := Complex.continuous_re.comp (field_continuous (jet_size (k:=4) le_rfl c).1)

theorem real_value (c : OrderSum wt (j+4) f) :
    (realJet c).J x = realPart (jacobi 0 f) x := by
  simp only [Jet.J,realJet,realPart,jacobi_field x c,expression,jacU,jacV,jacVd,Complex.add_re,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
  ring

end

/-! ## Real responses for every higher degree satisfy the classical Jacobi equation -/

section

open Frequency Evolution Evolution.Frozen LongPeriod CellFourier
variable {j m k : ℕ} {f g : ℤ → ℂ} (s : OrderSum wt j f)
  (x : ℝ)

variable (D : JacobiBasis 0)
include s

theorem field_add (t : OrderSum wt j g) : field (f+g) x = field f x + field g x := by
  apply HasSum.tsum_eq
  exact ((field_sum s x).add (field_sum t x)).congr_fun fun n => add_mul ..

theorem field_sub (t : OrderSum wt j g) : field (f-g) x = field f x - field g x := by
  apply HasSum.tsum_eq
  exact ((field_sum s x).sub (field_sum t x)).congr_fun fun n => sub_mul ..

omit s in
theorem field_mul (z : ℂ) (f : ℤ → ℂ) :
    field (fun n => z*f n) x = z * field f x := by
  simp only [field,series,mul_assoc,tsum_mul_left]

theorem coefficient_eq (m : ℕ) :
    field (speed D m f) x + expression (solve D m f) x = field f x := by
  obtain ⟨a,b,_⟩ := solve_bound D s m
  rw [← jacobi_field x a,← field_add b x (jacobi_order a),solve_eq D s]

def response (m : ℕ) := realJet (solve_bound D s m).1

theorem response_eq (m : ℕ) :
    rate m * (response s D m).v x + (response s D m).J x = realPart f x := by
  obtain ⟨a,b,_⟩ := solve_bound D s m
  rw [response,real_value,show (realJet a).v x = realPart (solve D m f) x by rfl]
  have e := congrArg Complex.re (show field (speed D m f) x + field (jacobi 0 (solve D m f)) x =
      field f x by rw [jacobi_field x a,coefficient_eq s x D])
  rw [show speed D m f = fun n => (rate m:ℂ)*solve D m f n by rfl,field_mul,Complex.add_re,
    Complex.re_ofReal_mul] at e
  exact e

theorem response_periodic (m : ℕ) :
    Function.Periodic (response s D m).v (2*π) :=
  fun x => congrArg Complex.re (field_period (solve_bound D s m).1 x)

end

end Departure

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Departure.stripe_order
#print axioms MigrationGeometry.Carrier.Departure.stripe_value
#print axioms MigrationGeometry.Carrier.Departure.jet_size
#print axioms MigrationGeometry.Carrier.Departure.jacobi_field
#print axioms MigrationGeometry.Carrier.Departure.field_sum
#print axioms MigrationGeometry.Carrier.Departure.field_period
#print axioms MigrationGeometry.Carrier.Departure.field_size
#print axioms MigrationGeometry.Carrier.Departure.jet_deriv
#print axioms MigrationGeometry.Carrier.Departure.real_value
#print axioms MigrationGeometry.Carrier.Departure.coefficient_eq
#print axioms MigrationGeometry.Carrier.Departure.response_eq
#print axioms MigrationGeometry.Carrier.Departure.response_periodic
