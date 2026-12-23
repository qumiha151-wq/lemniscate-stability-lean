import Migration.Carrier.SlowHeat.OddEstimates

/-! # A sign-preserving matched extension of arbitrary heat rates via Newton interpolation -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace SlowHeat

section
open Finset
variable {i j m : ℕ} {q t r D e : ℝ}
open Polynomial TimeFourier
namespace Reflection

/-- The rising product (X+1)...(X+k)/k! in the Newton basis. -/
def basis : ℕ → ℝ[X]
  | 0 => 1
  | k+1 => basis k * (Polynomial.X + C ((k:ℝ)+1)) * C (((k:ℝ)+1)⁻¹)

theorem order (k : ℕ) : (basis k).natDegree ≤ k := by
  induction k with
  | zero => simp [basis]
  | succ k h =>
    have a : (Polynomial.X+C ((k:ℝ)+1)).natDegree ≤ 1 :=
      (natDegree_add_le _ _).trans (by rw [natDegree_X,natDegree_C]; decide)
    rw [basis]
    exact natDegree_mul_le.trans (by
      rw [natDegree_C,add_zero]
      exact natDegree_mul_le.trans (add_le_add h a))

theorem at_one (k : ℕ) : (basis k).eval 1 = k+1 := by
  induction k with
  | zero => simp [basis]
  | succ k h =>
    have p : (k:ℝ)+1 ≠ 0 := by positivity
    rw [basis,eval_mul,eval_mul,h,eval_add,eval_X,eval_C,eval_C,Nat.cast_succ]
    field_simp
    ring

theorem binomial_step (n k : ℕ) :
    (n.choose (k+1) : ℝ)*(k+1) = (n.choose k:ℝ)*(n-k:ℝ) := by
  rcases le_or_gt k n with h|h
  · have e := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq n k)
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub h] using e
  · simp [Nat.choose_eq_zero_of_lt h,Nat.choose_eq_zero_of_lt (Nat.lt_succ_of_lt h)]

theorem at_node (n k : ℕ) : (basis k).eval (node n) = (-1)^k * (n.choose k:ℝ) := by
  induction k with
  | zero => simp [basis]
  | succ k h =>
    rw [basis,eval_mul,eval_mul,h,eval_add,eval_X,eval_C,eval_C,pow_succ,node]
    apply mul_right_cancel₀ (by positivity : (k:ℝ)+1 ≠ 0)
    rw [mul_assoc _ _ ((k:ℝ)+1),inv_mul_cancel₀ (by positivity),mul_one,
      mul_assoc _ (n.choose (k+1):ℝ),binomial_step]
    ring

end Reflection

end

/-! ## Positive expansion of the alternating reflection weights on an exponential -/

section
open Finset
variable {i j m : ℕ} {q t r D e : ℝ}
open Polynomial TimeFourier
namespace Reflection

def newton (m : ℕ) (y : ℝ) :=
  ∑ j ∈ range (m+1), C (y * (1-y)^j) * basis j

theorem node_value (h : i ≤ m) (y : ℝ) :
    (newton m y).eval (node i) = y^(i+1) := by
  simp only [newton,eval_finsetSum,eval_mul,eval_C,at_node]
  have r : ∑ j ∈ range (m+1), (y-1)^j*(i.choose j:ℝ) = y^i := by
    have v := add_pow (y-1) 1 i
    simp only [sub_add_cancel,one_pow,mul_one] at v
    rw [v]
    symm
    apply sum_subset (range_mono (Nat.succ_le_succ h))
    intro j _ hj
    simp only [Finset.mem_range,not_lt] at hj
    rw [Nat.choose_eq_zero_of_lt hj,Nat.cast_zero,mul_zero]
  rw [pow_succ,←r,sum_mul]
  apply sum_congr rfl
  intro j _
  rw [show 1-y= -(y-1) by ring,neg_pow]
  have u : (-1:ℝ)^j * (-1)^j = 1 := by rw [←mul_pow]; simp
  linear_combination y*(y-1)^j*(i.choose j:ℝ)*u

theorem one_value (m : ℕ) (y : ℝ) :
    (newton m y).eval 1 = y * ∑ j ∈ range (m+1), ((j:ℝ)+1)*(1-y)^j := by
  simp only [newton,eval_finsetSum,eval_mul,eval_C,at_one,mul_sum]
  exact sum_congr rfl fun i _ => by ring

theorem positive_formula (m : ℕ) (y : ℝ) :
    ∑ i ∈ range (m+1), coeff m i * y^(i+1) =
      y * ∑ j ∈ range (m+1), ((j:ℝ)+1)*(1-y)^j := by
  have d : (newton m y).natDegree ≤ m := by
    apply natDegree_sum_le_of_forall_le
    intro i hi
    apply natDegree_mul_le.trans
    rw [natDegree_C,zero_add]
    exact (order i).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  have v : (newton m y).degree < ((range (m+1)).card : WithBot ℕ) := by
    rw [card_range]
    exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le d))
  have e := congrArg (fun f : ℝ[X] => f.eval 1) (Lagrange.eq_interpolate node_inj.injOn v)
  simp only [Lagrange.interpolate_apply,eval_finsetSum,eval_mul,eval_C] at e
  rw [←one_value,e]
  apply sum_congr rfl
  intro i hi
  rw [node_value (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
  exact mul_comm _ _

end Reflection

end

/-! ## The matched extension dominates ordinary reflection at every nonnegative rate -/

section
open Finset
variable {i j m : ℕ} {q t r D e : ℝ}
open Polynomial TimeFourier
namespace Reflection

def jet (m j : ℕ) (r : ℝ) := extend m j (fun t => r^j * exp (r*t))
def atom (m : ℕ) := jet m 0

theorem past_jet (m j : ℕ) (r : ℝ) (h : t≤0) :
    jet m j r t = r^j * exp (r*t) := past h

theorem past_atom (m : ℕ) (r : ℝ) (h : t≤0) :
    atom m r t = exp (r*t) := by rw [atom,past_jet _ _ _ h,pow_zero,one_mul]

theorem derivative (h : j < m) (r t : ℝ) :
    HasDerivAt (jet m j r) (jet m (j+1) r t) t := by
  apply extension_derivative h
  intro x _
  apply (((hasDerivAt_id' x).const_mul r).exp.const_mul _).hasDerivWithinAt.congr_deriv
  ring

theorem future_atom (m : ℕ) (r : ℝ) (h : 0≤t) :
    atom m r t = exp (-r*t) *
      ∑ i ∈ range (m+1), ((i:ℝ)+1)*(1-exp (-r*t))^i := by
  rw [atom,jet,future (Nat.zero_le _) h,reflected,←positive_formula]
  apply sum_congr rfl
  intro i _
  simp only [pow_zero,mul_one,one_mul,←Real.exp_nat_mul,node,Nat.cast_succ]
  ring_nf

theorem stationary (m : ℕ) (t : ℝ) : atom m 0 t = 1 := by
  rcases le_or_gt t 0 with i|i
  · simp [past_atom _ _ i]
  · rw [atom,jet,future (Nat.zero_le _) i.le,reflected]
    simpa using (moment (Nat.zero_le m))

theorem lower (m : ℕ) (p : 0≤r) (t : ℝ) : exp (-(r * |t|)) ≤ atom m r t := by
  rcases le_total t 0 with i|i
  · rw [past_atom _ _ i,abs_of_nonpos i,mul_neg,neg_neg]
  rw [future_atom _ _ i,abs_of_nonneg i,←neg_mul]
  apply le_mul_of_one_le_right (exp_pos _).le
  have v : 0 ≤ 1-exp (-r*t) := sub_nonneg.mpr (exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr p) i))
  apply le_trans (b:=((0:ℕ):ℝ)+1)
  · simp
  · simpa using (single_le_sum (s:=Finset.range (m+1))
      (f:=fun j : ℕ => ((j:ℝ)+1)*(1-exp (-r*t))^j) (fun _ _ => by positivity)
      (show (0:ℕ) ∈ Finset.range (m+1) by simp))

end Reflection

end

/-! ## Sharp absolute and relative derivative bounds for the extended heat exponentials -/

section
open Finset
variable {i j m : ℕ} {q t r D e : ℝ}
open Polynomial TimeFourier
namespace Reflection

theorem jet_bound (m j : ℕ) (p : 0≤r) (t : ℝ) :
    |jet m j r t| ≤ cost m j * (r^j * exp (-(r * |t|))) := by
  rcases le_or_gt t 0 with h|h
  · rw [past_jet m j r h,abs_of_nonpos h,mul_neg,neg_neg,abs_of_nonneg (by positivity)]
    exact le_mul_of_one_le_left (by positivity) (cost_ge m j)
  rw [jet,TimeFourier.extend,if_neg h.not_ge,abs_of_pos h,reflected,cost,add_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (le_add_of_nonneg_left (by positivity))
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  rw [abs_mul,abs_of_nonneg (by positivity : 0≤r^j * exp (r*(node i*t)))]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg p j)
  rw [exp_le_exp,←mul_neg]
  exact mul_le_mul_of_nonneg_left (goes_back h.le i) p

theorem atom_bounds (m : ℕ) (p : 0≤r) (t : ℝ) :
    exp (-(r * |t|)) ≤ atom m r t ∧
      atom m r t ≤ cost m 0 * exp (-(r * |t|)) := by
  refine ⟨lower m p t,(le_abs_self _).trans ?_⟩
  simpa only [atom,pow_zero,one_mul] using jet_bound m 0 p t

theorem relative (m j : ℕ) (p : 0≤r) (t : ℝ) :
    |jet m j r t| ≤ cost m j * r^j * atom m r t := by
  have c := zero_le_one.trans (cost_ge m j)
  apply (jet_bound m j p t).trans
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_left (lower m p t) (by positivity)

theorem strict (m : ℕ) (p : 0≤r) (t : ℝ) : 0 < atom m r t :=
  (exp_pos _).trans_le (lower m p t)

end Reflection

end

end SlowHeat

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.SlowHeat.Reflection.at_node
#print axioms MigrationGeometry.Carrier.SlowHeat.Reflection.at_one
#print axioms MigrationGeometry.Carrier.SlowHeat.Reflection.positive_formula
#print axioms MigrationGeometry.Carrier.SlowHeat.Reflection.derivative
#print axioms MigrationGeometry.Carrier.SlowHeat.Reflection.lower
#print axioms MigrationGeometry.Carrier.SlowHeat.Reflection.jet_bound
#print axioms MigrationGeometry.Carrier.SlowHeat.Reflection.relative
