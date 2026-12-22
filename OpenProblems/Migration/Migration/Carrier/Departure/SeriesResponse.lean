import Migration.Carrier.Departure.AmplitudeAlgebra
import Migration.Carrier.CellFourier.ColumnPairing

/-! # The joint coefficient inverse and its six convergent physical series -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Departure

section

open Frequency Evolution Evolution.Frozen LongPeriod CellFourier
variable {j m k : ℕ} {f : ℤ → ℂ}

open Wiener Assembly
variable {A B C : ℝ} {u v : ℝ → ℂ}

variable {p q : ℕ → ℝ → ℂ} {a b : ℕ → ℝ}

variable {F G : Profile} (h : Budget j F A) (g : Budget j G B)

open Modulation.Vertical
variable (D : JacobiBasis 0) (j : ℕ) (X Y : Space) (i : Fin 6) (y : Point)

def output (m : ℕ) (f : ℤ → ℂ) (i : Fin 6) : ℤ → ℂ :=
  if i.val < 5 then jet i.val (solve D m f) else speed D m f

theorem output_bound (s : OrderSum wt j f) (m : ℕ) :
    OrderSum wt j (output D m f i) ∧
    orderNorm wt j (output D m f i) ≤ cost j * orderNorm wt j f := by
  obtain ⟨u,v,w⟩ := solve_bound D s m
  rw [output]
  split
  next l =>
    obtain ⟨t,d⟩ := jet_size (k:=i.val) (by omega) u
    exact ⟨t,d.trans ((le_add_of_nonneg_right (norm_nn wt_weight.nn _ _)).trans w)⟩
  exact ⟨v,(le_add_of_nonneg_left (norm_nn wt_weight.nn _ _)).trans w⟩

theorem output_sub {g : ℤ → ℂ} (s : OrderSum wt j f) (t : OrderSum wt j g) (m : ℕ) :
    output D m (f-g) i = output D m f i - output D m g i := by
  unfold output
  split
  · rw [solve_sub D s m t]
    funext n
    simp [jet,scalarTerm,mul_sub]
  exact speed_sub D s m t

def part (n : ℕ) := field (output D n (Space.coeff j X n) i)

def stage := evaluate (part D j X i)

theorem parts : Rows j (part D j X i) (fun n => cost j*‖X n‖) := by
  refine ⟨fun n => ?_,(Space.norm_sum X).summable.mul_left _⟩
  obtain ⟨s,r⟩ := output_bound D j i (Space.row_sum j X n) n
  rw [Space.row_size] at r
  exact Wiener.Bound.enlarge (row_field s) r

theorem stage_size : Budget j (stage D j X i) (cost j*‖X‖) :=
  ⟨_,_,parts D j X i,rfl,((Space.norm_sum X).mul_left (cost j)).tsum_eq.le⟩

theorem stage_sub : stage D j (X-Y) i = stage D j X i - stage D j Y i := by
  rw [stage,show part D j (X-Y) i = part D j X i - part D j Y i from ?_]
  · exact (parts D j X i).eval_sub (parts D j Y i)
  funext n x
  have s := Space.row_sum j X n
  have t := Space.row_sum j Y n
  rw [part,Space.coeff_sub,output_sub D j i s t]
  exact field_sub (output_bound D j i s n).1 x (output_bound D j i t n).1

end

/-! ## Recovering the periodic equation for the entire convergent expansion -/

section

open Frequency Evolution Evolution.Frozen LongPeriod CellFourier
variable {j m k : ℕ} {f : ℤ → ℂ}

open Wiener Assembly
variable {A B C : ℝ} {u v : ℝ → ℂ}

variable {p q : ℕ → ℝ → ℂ} {a b : ℕ → ℝ}

variable {F G : Profile} (h : Budget j F A) (g : Budget j G B)

open Modulation.Vertical
variable (D : JacobiBasis 0) (j : ℕ) (X Y : Space) (i : Fin 6) (y : Point)

def state : Point → RealJet := fun y =>
  let f := fun i => (stage D j X i y).re
  (f 0,f 1,f 2,f 3,f 4,f 5)

def powerJet (n : ℕ) (x : ℝ) : RealJet :=
  let V := response (Space.row_sum j X n) D n
  entries V x (rate n * V.v x)

theorem state_entry : select (state D j X y) i = (stage D j X i y).re := by
  fin_cases i <;> rfl

theorem part_entry (n : ℕ) (x : ℝ) :
    select (powerJet D j X n x) i = (part D j X i n x).re := by
  fin_cases i
  · change _ = (field (jet 0 _) _).re
    rw [jet_zero]
    rfl
  all_goals first | rfl | skip
  change _ = (field (fun l => (rate n:ℂ)*solve D n (Space.coeff j X n) l) x).re
  rw [field_mul,Complex.re_ofReal_mul]
  rfl

theorem state_sub : state D j (X-Y) = state D j X - state D j Y := by
  funext y
  simp only [state,stage_sub,Pi.sub_apply,Complex.sub_re,Prod.mk_sub_mk]

theorem entry_sum : HasSum (fun n => (y.1:ℝ)^n * select (powerJet D j X n y.2) i)
    (select (state D j X y) i) := by
  rw [state_entry]
  apply (Complex.reCLM.hasSum ((parts D j X i).value y)).congr_fun
  intro n
  simp only [var,part_entry,Complex.reCLM_apply,← Complex.ofReal_pow,Complex.re_ofReal_mul]

def linear (x : ℝ) (v : RealJet) := v.2.2.2.2.2 + jacReal x v

theorem term_linear (n : ℕ) (x : ℝ) :
    linear x (powerJet D j X n x) = (Space.rows j X n x).re :=
  response_eq (Space.row_sum j X n) x D n

theorem state_equation :
    linear y.2 (state D j X y) = (Space.val j X y).re := by
  have s (i : Fin 6) := entry_sum D j X i y
  have u := (s 5).add (((s 4).add
    ((((s 2).mul_left (Carrier.k y.2^2)).add
      ((s 1).mul_left (2*Carrier.k y.2*Carrier.p y.2))).mul_left (5/2))).add
    ((s 0).mul_left (3*Carrier.p y.2^2-Carrier.k y.2^4/2)))
  apply u.unique
  apply (Complex.reCLM.hasSum ((Space.valid j X).value y)).congr_fun
  intro n
  simp only [var,Complex.reCLM_apply,← Complex.ofReal_pow,Complex.re_ofReal_mul,
    ← term_linear D j X,linear,jacReal,select]
  ring

end

/-! ## Uniform control of the real state and its differences -/

section

open Frequency Evolution Evolution.Frozen LongPeriod CellFourier
variable {j m k : ℕ} {f : ℤ → ℂ}

open Wiener Assembly
variable {A B C : ℝ} {u v : ℝ → ℂ}

variable {p q : ℕ → ℝ → ℂ} {a b : ℕ → ℝ}

variable {F G : Profile} (h : Budget j F A) (g : Budget j G B)

open Modulation.Vertical
variable (D : JacobiBasis 0) (j : ℕ) (X Y : Space) (i : Fin 6) (y : Point)

def Limits (j : ℕ) (R : Point → RealJet) (A : ℝ) : Prop :=
  ∀ i, Budget j (fun y => Complex.ofReal (select (R y) i)) A

theorem state_limits : Limits j (state D j X) (cost j*‖X‖) := by
  intro i
  simp only [state_entry]
  exact (stage_size D j X i).real

theorem state_difference :
    Limits j (state D j X - state D j Y) (cost j*dist X Y) := by
  rw [dist_eq_norm,← state_sub]
  exact state_limits D j (X-Y)

theorem state_zero : state D j 0 = 0 := by
  simpa using state_sub D j 0 0

theorem analytic_inverse :
    ∃ C : ℝ, 0 < C ∧ ∃ Q : Space → Point → RealJet, Q 0 = 0 ∧
      (∀ X Y, Q (X-Y) = Q X - Q Y) ∧
      (∀ X, Limits j (Q X) (C*‖X‖)) ∧
      ∀ X y, linear y.2 (Q X y) = (Space.val j X y).re := by
  obtain ⟨D⟩ := jacobi_basis zero_band
  exact ⟨_,cost_pos j,state D j,state_zero D j,state_sub D j,state_limits D j,state_equation D j⟩

end

end Departure

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Departure.output_bound
#print axioms MigrationGeometry.Carrier.Departure.stage_size
#print axioms MigrationGeometry.Carrier.Departure.stage_sub
#print axioms MigrationGeometry.Carrier.Departure.part_entry
#print axioms MigrationGeometry.Carrier.Departure.entry_sum
#print axioms MigrationGeometry.Carrier.Departure.state_equation
#print axioms MigrationGeometry.Carrier.Departure.state_limits
#print axioms MigrationGeometry.Carrier.Departure.state_difference
#print axioms MigrationGeometry.Carrier.Departure.analytic_inverse
