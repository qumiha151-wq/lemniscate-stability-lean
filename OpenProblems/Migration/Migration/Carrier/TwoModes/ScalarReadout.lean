import Migration.Carrier.TwoModes.ClockMultiplication

/-! # From the two-component residual to the physical normal profile -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace TwoModes

section

open Frequency Evolution Center
variable {m n l : ℤ} {j k : ℕ}

open Macro MovingFrame PhaseLinear
variable {N R : ℤ} {A B a b K : ℝ} {H : Tangent}
  (g : Dilation A B a b (rate N)) (L : PhaseLinear.Source H A B) (G : Solver H.system A B)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {S : Scale a b E} (V : Times S)

variable {f u : DataSum E} {y : Slot → Paths a b} {z : Slot → E}

open LongPeriod
variable {η : ℝ} {M : ℤ → ℝ}

variable {D : JacobiBasis 0} {P : Samples} {x : ℤ → ℤ → E} {C Q : ℝ}

variable {w v p : Slot → E}

def spatialRow (H : Tangent) (w : Slot → E) (i m : Slot) :=
  V.op (g.path (H.system.coeff A B i m)) (w m)

def spatial (H : Tangent) (w : Slot → E) (i : Slot) := ∑' m, spatialRow g V H w i m

def readPlane (H : Tangent) (w v : Slot → E) :=
  mult g V H.divide.mat (v - spatial g V H w)

variable [CompleteSpace E]

theorem spatial_sum {d : Slot → E} (n : 0 < N) (q : OrderSum (bandSize N) j p)
    (h : ∀ i, HasSum (responseEntry g V H p w i) (v i + d i)) (i : Slot) :
    HasSum (spatialRow g V H w i) (v i + d i - mult g V H.multiply.mat p i) := by
  apply ((h i).sub ((product_sum g V n H.multiply.mat q).1 i)).congr_fun
  intro m
  rw [responseEntry,sourceEntry,productRow,add_sub_cancel_left]
  rfl

theorem plane_error {d : Slot → E} (n : 0 < N) (r : Reciprocal g V H)
    (q : OrderSum (bandSize N) j p) (t : OrderSum (bandSize N) j d)
    (h : ∀ i, HasSum (responseEntry g V H p w i) (v i + d i)) :
    readPlane g V H w v = p - mult g V H.divide.mat d := by
  have z : v - spatial g V H w = mult g V H.multiply.mat p - d := by
    funext i
    rw [Pi.sub_apply,Pi.sub_apply,spatial,(spatial_sum g V n q h i).tsum_eq]
    abel
  rw [readPlane,z,product_sub g V n _ (product_sum g V n H.multiply.mat q).2 t,
    r _ (summable_order q)]

end

/-! ## The normal dot product is a bounded lift to two-frequency space -/

section

open Frequency Evolution Center
variable {m n l : ℤ} {j k : ℕ}

open Macro LongPeriod
variable {N R : ℤ} {η : ℝ} {M : ℤ → ℝ}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f : Slot → ℝ} {y : Slot → E} {P : Slot → Slot → E}

open PhaseLinear
variable {v : Slot → E}

def normalLift (v : Slot → E) (m l : ℤ) := X l • v (false,m) + Y l • v (true,m)

def normalCost (j : ℕ) := orderNorm wt j X + orderNorm wt j Y

theorem normal_nn (j : ℕ) : 0 ≤ normalCost j :=
  add_nonneg (norm_nn (fun i => (wt_pos i).le) _ _) (norm_nn (fun i => (wt_pos i).le) _ _)

theorem normal_element {Z : ℤ → ℂ} (a : Fast Z) (x : E) (j : ℕ) :
    OrderSum wt j (fun l => Z l • x) ∧
    orderNorm wt j (fun l => Z l • x) = ‖x‖ * orderNorm wt j Z :=
  order_ratio (a.summable j) (fun l => by rw [norm_smul,mul_comm])

theorem normal_row (v : Slot → E) (m : ℤ) (j : ℕ) :
    OrderSum wt j (normalLift v m) ∧ orderNorm wt j (normalLift v m) ≤
      ‖v (false,m)‖ * orderNorm wt j X + ‖v (true,m)‖ * orderNorm wt j Y := by
  obtain ⟨s,u⟩ := normal_element normalX_cell.fast (v (false,m)) j
  obtain ⟨t,w⟩ := normal_element normalY_cell.fast (v (true,m)) j
  obtain ⟨l,e⟩ := order_add wt_weight s t
  exact ⟨l,e.trans_eq (congrArg₂ (·+·) u w)⟩

omit [NormedSpace ℂ E] in
theorem component_bound (a : OrderSum (bandSize N) j v) (e : Bool) :
    OrderSum (weight N) j (fun m => v (e,m)) ∧
    orderNorm (weight N) j (fun m => v (e,m)) ≤ orderNorm (bandSize N) j v := by
  have b := a.prod_factor e
  refine ⟨b,Summable.tsum_le_tsum_of_inj (fun m => (e,m)) ?_ ?_ (fun _ => le_rfl) b a⟩
  · exact fun _ _ h => congrArg Prod.snd h
  exact fun i _ => mul_nonneg (pow_pos (band_pos N i) _).le (norm_nonneg _)

end

/-! ## Bound the translated scalar profile and its restriction to the long period -/

section

open Frequency Evolution Center
variable {m n l : ℤ} {j k : ℕ}

open Macro LongPeriod
variable {N R : ℤ} {η : ℝ} {M : ℤ → ℝ}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f : Slot → ℝ} {y : Slot → E} {P : Slot → Slot → E}

open PhaseLinear
variable {v : Slot → E}

theorem normal_bound (a : OrderSum (bandSize N) j v) :
    Mixed (weight N) j wt j (normalLift v) ∧
    mixedNorm (weight N) j wt j (normalLift v) ≤ normalCost j * orderNorm (bandSize N) j v := by
  obtain ⟨s,b⟩ := component_bound a false
  obtain ⟨t,c⟩ := component_bound a true
  have w := (s.hasSum.mul_right (orderNorm wt j X)).add (t.hasSum.mul_right (orderNorm wt j Y))
  have p (m) : weight N m ^ j * orderNorm wt j (normalLift v m) ≤
      weight N m ^ j * ‖v (false,m)‖ * orderNorm wt j X +
      weight N m ^ j * ‖v (true,m)‖ * orderNorm wt j Y := by
    rw [mul_assoc,mul_assoc (weight N m ^ j),← mul_add]
    exact mul_le_mul_of_nonneg_left (normal_row v m j).2 (pow_pos (weight_pos ..) _).le
  have u := w.summable.of_nonneg_of_le (fun i => mul_nonneg (pow_pos (weight_pos N i) _).le
    (norm_nn (fun n => (wt_pos n).le) _ _)) p
  refine ⟨⟨fun m => (normal_row v m j).1,u⟩,(hasSum_le p u.hasSum w).trans ?_⟩
  rw [normalCost,mul_comm (_+_),mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right b (norm_nn (fun n => (wt_pos n).le) _ _))
    (mul_le_mul_of_nonneg_right c (norm_nn (fun n => (wt_pos n).le) _ _))

def normalOut (N : ℤ) (v : Slot → E) := fold N 0 (normalLift v)

theorem normal_out [CompleteSpace E] (p : 0 < N) (a : OrderSum (bandSize N) j v) :
    OrderSum (weight N) j (normalOut N v) ∧
    orderNorm (weight N) j (normalOut N v) ≤ normalCost j * orderNorm (bandSize N) j v := by
  obtain ⟨s,u⟩ := normal_bound a
  obtain ⟨t,h⟩ := narrow p s
  exact ⟨t,h.trans u⟩

end

/-! ## Absolute convergence permits simultaneous restriction and subtraction -/

section

open Frequency Evolution Center
variable {m n l : ℤ} {j k : ℕ}

open Macro LongPeriod
variable {N R : ℤ} {η : ℝ} {M : ℤ → ℝ}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f : Slot → ℝ} {y : Slot → E} {P : Slot → Slot → E}

open PhaseLinear
variable {v : Slot → E}

variable [CompleteSpace E]

omit [NormedSpace ℂ E] in
theorem folded_sum {x : ℤ → ℤ → E} (a : Mixed (weight N) j wt j x) (q : ℤ) :
    HasSum (fun l => x (slow N 0 q l) l) (fold N 0 x q) := by
  have e : Function.Injective (fun l => (slow N 0 q l,l)) := fun _ _ h => congrArg Prod.snd h
  exact ((a.absolute (weight_one N) wt_one).comp_injective e).of_norm.hasSum

theorem normal_sub {w : Slot → E} (a : OrderSum (bandSize N) j v) (b : OrderSum (bandSize N) j w) :
    normalOut N (v-w) = normalOut N v - normalOut N w := by
  funext q
  apply HasSum.tsum_eq
  apply ((folded_sum (normal_bound a).1 q).sub
    (folded_sum (normal_bound b).1 q)).congr_fun
  intro l
  simp only [normalLift,Pi.sub_apply,smul_sub,add_sub_add_comm]

end

end TwoModes

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.TwoModes.spatial_sum
#print axioms MigrationGeometry.Carrier.TwoModes.plane_error
#print axioms MigrationGeometry.Carrier.TwoModes.normal_row
#print axioms MigrationGeometry.Carrier.TwoModes.component_bound
#print axioms MigrationGeometry.Carrier.TwoModes.normal_bound
#print axioms MigrationGeometry.Carrier.TwoModes.normal_out
#print axioms MigrationGeometry.Carrier.TwoModes.folded_sum
#print axioms MigrationGeometry.Carrier.TwoModes.normal_sub
