import Migration.Carrier.CellFourier.RealJacobi

/-! # The real column pairing equals all the lower terms in the original differential -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace CellFourier

section

open Modulation PhaseLinear
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def coord (z : ℂ) (i : Bool) := if i then z.im else z.re

def select {E : Type*} (p : E × E × E × E × E × E) : Fin 6 → E
  | 0 => p.1
  | 1 => p.2.1
  | 2 => p.2.2.1
  | 3 => p.2.2.2.1
  | 4 => p.2.2.2.2.1
  | 5 => p.2.2.2.2.2

def inputAt (e : ℝ) (a b w : ℂ) (q : Horizontal.High) (v : Vertical.RealJet) : Column → ℝ
  | .inl (r,i) => match r with
    | 0 => e^2 * coord a i
    | 1 => e * coord b i
    | 2 => e * coord w i
  | .inr (.inl (r,i)) => coord (select q r) i
  | .inr (.inr r) => e * select v r

theorem two_axes (T : E →L[ℝ] ℝ) (f : ℂ → E) (z : ℂ)
    (h : f z = z.re • f 1 + z.im • f Complex.I) :
    ∑ i, T (f (PhaseLinear.axis i)) * coord z i = T (f z) := by
  rw [Fintype.sum_bool,h,map_add,map_smul,map_smul]
  simp only [PhaseLinear.axis,coord,if_true,Bool.false_eq_true,if_false,smul_eq_mul]
  ring

theorem sum_positions (T : (E × E × E × E × E × E) →L[ℝ] ℝ)
    (z : E × E × E × E × E × E) :
    ∑ i, T (position (select z i) i) = T z := by
  rw [Fin.sum_univ_six,← map_add,← map_add,← map_add,← map_add,← map_add]
  congr 1
  ext <;> simp [position,select]

theorem position_axes (T : Horizontal.High →L[ℝ] ℝ) (z : ℂ) (r : Fin 6) :
    ∑ i, T (position (PhaseLinear.axis i) r) * coord z i = T (position z r) := by
  apply two_axes T (fun y => position y r) z
  fin_cases r <;> simp [position,Prod.smul_mk,Complex.real_smul,Complex.re_add_im]

theorem position_scalar (z : ℝ) (r : Fin 6) :
    position z r = z • position (1:ℝ) r := by
  fin_cases r <;> simp [position,Prod.smul_mk]

end

/-! ## The six lower horizontal coordinates recover the slope and time columns -/

section

open Modulation PhaseLinear
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable (R : Remainders) (p : CellPoint) (e : ℝ) (a b w : ℂ)
  (q : Horizontal.High) (v : Vertical.RealJet)

theorem divided_axes (z : ℂ) :
    z / drift = z.re • ((1:ℂ)/drift) + z.im • (Complex.I/drift) := by
  rw [Complex.real_smul,Complex.real_smul,← mul_div_assoc,← mul_div_assoc,
    ← add_div,mul_one,Complex.re_add_im]

theorem slope_pairing :
    ∑ i, R.slope p (PhaseLinear.axis i / drift) * coord a i = R.slope p (a/drift) :=
  two_axes _ (fun z => z/drift) a (divided_axes a)

theorem space_pairing :
    ∑ i, R.low p (Horizontal.secondTime (PhaseLinear.axis i) 0) * coord b i =
      R.low p (Horizontal.secondTime b 0) := by
  apply two_axes _ (fun z => Horizontal.secondTime z 0) b
  simpa [Horizontal.secondTime,Prod.smul_mk] using divided_axes b

theorem time_pairing :
    ∑ i, R.low p (Horizontal.secondTime 0 (PhaseLinear.axis i)) * coord w i =
      R.low p (Horizontal.secondTime 0 w) := by
  apply two_axes _ (fun z => Horizontal.secondTime 0 z) w
  simp [Horizontal.secondTime,Prod.smul_mk,Complex.real_smul,Complex.re_add_im]

theorem low_pairing :
    (∑ s : Fin 3 × Bool, (column R (.inl s) p).re * inputAt e a b w q v (.inl s)) =
      e^2 * R.slope p (a/drift) + e * R.low p (Horizontal.secondTime b w) := by
  have h : Horizontal.secondTime b w =
      Horizontal.secondTime b 0 + Horizontal.secondTime 0 w := by simp [Horizontal.secondTime]
  rw [Fintype.sum_prod_type,Fin.sum_univ_three]
  change (∑ i, (R.slope p (PhaseLinear.axis i / drift)) * (e^2 * coord a i)) +
    (∑ i, R.low p (Horizontal.secondTime (PhaseLinear.axis i) 0) * (e * coord b i)) +
    (∑ i, R.low p (Horizontal.secondTime 0 (PhaseLinear.axis i)) * (e * coord w i)) = _
  rw [h,map_add,← slope_pairing,← space_pairing,← time_pairing,mul_add,
    Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← add_assoc]
  simp only [mul_left_comm (e^2),mul_left_comm e]

end

/-! ## The column sum is exactly the remainder in the physical differential -/

section

open Modulation PhaseLinear
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable (R : Remainders) (p : CellPoint) (e : ℝ) (a b w : ℂ)
  (q : Horizontal.High) (v : Vertical.RealJet)

theorem high_pairing :
    (∑ s : Fin 6 × Bool, (column R (.inr (.inl s)) p).re *
      inputAt e a b w q v (.inr (.inl s))) = R.high p q := by
  rw [Fintype.sum_prod_type]
  change (∑ r, ∑ i, R.high p (position (PhaseLinear.axis i) r) * coord (select q r) i) = _
  simp only [position_axes,sum_positions]

theorem normal_pairing :
    (∑ i : Fin 6, (column R (.inr (.inr i)) p).re * inputAt e a b w q v (.inr (.inr i))) =
      e * R.normal p v := by
  change (∑ i : Fin 6, R.normal p (position (1:ℝ) i) * (e * select v i)) = _
  rw [← sum_positions (R.normal p) v,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [position_scalar (select v i),map_smul,smul_eq_mul]
  ring

def remainder (R : Remainders) (p : CellPoint) (a b w : ℂ) (q : Horizontal.High)
    (v : Vertical.RealJet) :=
  p.1^2 * R.slope p (a/drift) + p.1 * R.low p (Horizontal.secondTime b w) +
    R.high p q + p.1 * R.normal p v

theorem sum_pairing :
    ∑ i, (column R i p).re * inputAt p.1 a b w q v i = remainder R p a b w q v := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,low_pairing,high_pairing,normal_pairing]
  exact (add_assoc ..).symm

theorem column_real (i : Column) : (column R i p).im = 0 := by
  rcases i with (⟨r,h⟩ | ⟨r,h⟩ | r)
  · fin_cases r <;> rfl
  · rfl
  rfl

end

end CellFourier

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.CellFourier.sum_positions
#print axioms MigrationGeometry.Carrier.CellFourier.position_axes
#print axioms MigrationGeometry.Carrier.CellFourier.low_pairing
#print axioms MigrationGeometry.Carrier.CellFourier.sum_pairing
#print axioms MigrationGeometry.Carrier.CellFourier.column_real
