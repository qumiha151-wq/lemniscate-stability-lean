import Migration.Carrier.Departure.PowerRemainder
import Migration.Carrier.Orbit.FiveBounds

/-! # The exact cell law has a uniformly controlled quadratic remainder -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Departure

section

open Frequency CellFourier Wiener
variable {j k l : ℕ} {A B C δ d : ℝ} {F G : Profile}

open Modulation Modulation.Vertical
variable (x : ℝ) (q : RealJet)

def normalMap (x : ℝ) : RealJet →L[ℝ] Fields :=
  (ContinuousLinearMap.fst ℝ Fields Fields).comp (matrix x)

def base : Fields := frozen 1

def check (x : ℝ) (p : Fields) : ℂ := Polynomial.test x 1 1 p

theorem base_value : check x base = 0 := by
  have u := Polynomial.at_base x 1 (p:=base) (by exact one_ne_zero)
  change ((Polynomial.test x base.1 1 base):ℂ) = 0
  rw [u]
  simp [base,frozen,Modulation.law,rest,first,second,transverse]

theorem normalMap_eq : normalMap x q = (components x q).1 := by
  change (matrix x q).1 = _
  rw [matrix_apply]

theorem normal_jac : Modulation.jac x base (normalMap x q) = linear x q := by
  change Modulation.jac x (frozen 1) _ = _
  rw [normalMap_eq,components,frozen_jac one_ne_zero,transverse_sub,
    show transverse x (Modulation.weight 1 * (N x * (q.2.2.2.2.2:ℂ))) = q.2.2.2.2.2 by
      simpa using temporal x 1 q.2.2.2.2.2,transverse_scale,transverse_eq]
  simp only [div_one,tx,ty,pair,linear,jacReal,Complex.conj_re,Complex.conj_im,Complex.add_im,
    Complex.add_re,Complex.ofReal_im,Complex.ofReal_re,Complex.mul_im,Complex.mul_re,
    Complex.I_re,Complex.I_im]
  have u := stress_pos
  field_simp
  ring

theorem check_derivative :
    HasDerivAt (fun t : ℝ => check x (base + t • normalMap x q)) (linear x q:ℂ) 0 := by
  have b : Polynomial.test x base.1 1 base = 0 := Complex.ofReal_eq_zero.mp (base_value x)
  have l := Polynomial.linear x 1 (p:=base) (by exact one_ne_zero) (normalMap x q)
  rw [b,normal_jac,show ‖base.1‖ = 1 from norm_one] at l
  simp only [one_pow,one_mul,inv_one,mul_zero,zero_mul,sub_zero] at l
  exact l.ofReal_comp

end

/-! ## A uniform bound for every column of the real normal variation -/

section

open Frequency CellFourier Wiener
variable {j k l : ℕ} {A B C δ d : ℝ} {F G : Profile}

open Modulation Modulation.Vertical
variable (x : ℝ) (q : RealJet)

variable {P Q : Point → RealJet} (m : Fin 5) (i : Fin 6)

theorem Flat.combine {ι : Type} {f : ι → Profile} {a : ι → ℝ} (t : Finset ι)
    (h : ∀ i ∈ t, Flat j k (f i) (a i)) :
    Flat j k (∑ i ∈ t, f i) (∑ i ∈ t, a i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using Flat.zero j k
  | @insert i t z ih =>
    rw [Finset.sum_insert z,Finset.sum_insert z]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun k u => h k (Finset.mem_insert_of_mem u))

def col (m : Fin 5) (i : Fin 6) (x : ℝ) :=
  Orbit.component m (normalMap x (position (1:ℝ) i))

theorem col_smooth : SmoothCell (col m i) := by
  refine ⟨fun x => ?_,(Orbit.component m).contDiff.comp
    ((matrix_smooth.clm_apply (contDiff_const (c:=position (1:ℝ) i))).fst)⟩
  simp only [col,normalMap,ContinuousLinearMap.comp_apply,matrix_period x]

theorem axis_formula (P : Point → RealJet) :
    (fun y : Point => Orbit.component m (normalMap y.2 (P y))) =
      ∑ i, (fun y => Complex.ofReal (select (P y) i)) * Departure.lift (col m i) := by
  funext y
  rw [← Orbit.positions (normalMap y.2) (P y),map_sum,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [position_scalar,map_smul,map_smul,Complex.real_smul]
  rfl

def Order (j k : ℕ) (P : Point → RealJet) (A : ℝ) :=
  ∀ i, Flat j k (fun y => Complex.ofReal (select (P y) i)) A

theorem columns (j : ℕ) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ {P A}, Order j 1 P A → ∀ m, Flat j 1
      (fun y => Orbit.component m (normalMap y.2 (P y))) (K*A) := by
  choose b h l using fun m i => row_known (col_smooth m i) j
  have r m : 0 ≤ ∑ i, b m i := Finset.sum_nonneg fun i _ => h m i
  refine ⟨∑ m, ∑ i, b m i,Finset.sum_nonneg fun m _ => r m,?_⟩
  intro P A d m
  rw [axis_formula]
  have e := Flat.combine Finset.univ (fun i _ => (d i).right (Budget.only_row (l m i)))
  rw [← Finset.mul_sum,mul_comm] at e
  exact e.mono (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f:=fun m => ∑ i, b m i) (fun m _ => r m) (Finset.mem_univ _)) (d 0).nn)

end

/-! ## Uniform first-order inputs at a frozen stationary cell -/

section

open Frequency CellFourier Wiener
variable {j k l : ℕ} {A B C δ d : ℝ} {F G : Profile}

open Modulation Modulation.Vertical
variable (x : ℝ) (q : RealJet)

variable {P Q : Point → RealJet} (m : Fin 5) (i : Fin 6)

variable {K : ℝ} (t : 0 ≤ δ) (w : 0 ≤ d)

def vector (P Q : Point → RealJet) : Slot → Point → RealJet
  | .left => P
  | .right => Q
  | .path t => t • (P-Q)

def sample (P Q : Point → RealJet) (s : Slot) (y : Point) : Polynomial.Data :=
  ⟨y.2,1,1,base + normalMap y.2 (vector P Q s y)⟩

def column (P : Point → RealJet) (m : Fin 5) :=
  fun y => Orbit.component m (normalMap y.2 (P y))

def tested (P Q : Point → RealJet) (m : Fin 5) :=
  pull (sample P Q) (fun u => Orbit.component m u.p)

theorem tested_base (P Q : Point → RealJet) :
    tested P Q m (.path 0) = fun _ => Orbit.component m base := by
  funext y
  simp [tested,pull,sample,vector]

theorem tested_left (P Q : Point → RealJet) :
    tested P Q m .left - tested P Q m (.path 0) = column P m := by
  rw [tested_base]
  funext y
  simp [tested,pull,sample,vector,column]

theorem tested_right (P Q : Point → RealJet) :
    tested P Q m .right - tested P Q m (.path 0) = column Q m := by
  rw [tested_base]
  funext y
  simp [tested,pull,sample,vector,column]

theorem tested_diff (P Q : Point → RealJet) :
    tested P Q m .left - tested P Q m .right = column (P-Q) m := by
  funext y
  simp [tested,pull,sample,vector,column]

theorem tested_d (P Q : Point → RealJet) :
    Direction (tested P Q m) (tested P Q m .left - tested P Q m .right) := by
  rw [tested_diff]
  intro y
  simp only [tested,pull,sample,vector,Pi.smul_apply,map_smul,map_add]
  exact ((hasDerivAt_id' (0:ℝ)).smul_const (column (P-Q) m y)).const_add _ |>.congr_deriv
    (one_smul ℝ _)

theorem tested_ready (h : 1 ≤ K) (c : Flat j 1 (column P m) (K*δ))
    (e : Flat j 1 (column Q m) (K*δ)) (l : Flat j 1 (column (P-Q) m) (K*d)) :
    0 ≤ δ → 0 ≤ d → Estimate j δ d (tested P Q m) K := by
  intro t w
  apply Estimate.affine t w _ _ _ _ (tested_d m P Q)
  · rw [tested_base]
    refine (Budget.constant _ _).mono (le_trans ?_ h)
    fin_cases m <;> simp [Orbit.component,base,frozen]
  · rwa [tested_left]
  · rwa [tested_right]
  rwa [tested_diff]

end

/-! ## Controlling all ten entries of the cleared normal law -/

section

open Frequency CellFourier Wiener
variable {j k l : ℕ} {A B C δ d : ℝ} {F G : Profile}

open Modulation Modulation.Vertical
variable (x : ℝ) (q : RealJet)

variable {P Q : Point → RealJet} (m : Fin 5) (i : Fin 6)

variable {K : ℝ} (t : 0 ≤ δ) (w : 0 ≤ d)

theorem fixed_slots (j : ℕ) : ∃ M : ℝ, 1 ≤ M ∧
    Budget j (fun y => (Carrier.k y.2:ℂ)) M ∧ Budget j (fun y => T y.2) M := by
  obtain ⟨R,_,r⟩ := row_known
    (u:=fun x => (Carrier.k x:ℂ))
    ⟨fun x => congrArg Complex.ofReal (k_period x),Complex.ofRealCLM.contDiff.comp k_smooth⟩ j
  obtain ⟨S,_,s⟩ := row_known (u:=T) ⟨T_period,T_smooth⟩ j
  exact ⟨max 1 (max R S),le_max_left _ _,
    (Budget.only_row r).mono ((le_max_left _ _).trans (le_max_right _ _)),
    (Budget.only_row s).mono ((le_max_right _ _).trans (le_max_right _ _))⟩

include t w in
theorem fixed_ready (p : 1 ≤ K)
    (u : Budget j (fun y => (Carrier.k y.2:ℂ)) K) (v : Budget j (fun y => T y.2) K)
    (z : ∀ m, Estimate j δ d (tested P Q m) K) :
    Inputs j δ d (sample P Q) Polynomial.low Polynomial.high K := by
  have e := Estimate.const t w ((Budget.unit j).mono p)
  constructor
  · intro f hf
    simp only [Polynomial.low,mem_insert_iff,mem_singleton_iff] at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl
    · exact e
    · change Estimate _ _ _ (fun _ _ => (1:ℂ)⁻¹) K
      rw [inv_one]
      exact e
    · change Estimate _ _ _ (fun _ _ => (Polynomial.scale 1 1:ℂ)) K
      simp only [Polynomial.scale,norm_one,one_pow,mul_one,inv_one,Complex.ofReal_one]
      exact e
    · exact Estimate.const t w u
    · exact Estimate.const t w v
    exact z 0
  intro f hf
  simp only [Polynomial.high,mem_insert_iff,mem_singleton_iff] at hf
  rcases hf with rfl|rfl|rfl|rfl
  · exact z 1
  · exact z 2
  · exact z 3
  exact z 4

def Usable (j : ℕ) (δ d A : ℝ) (P Q : Point → RealJet) : Prop :=
  Order j 1 P (A*δ) ∧ Order j 1 Q (A*δ) ∧ Order j 1 (P-Q) (A*d)

theorem input_cost (j : ℕ) (A : ℝ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {P Q δ d}, 0 ≤ δ → 0 ≤ d → Usable j δ d A P Q →
      Inputs j δ d (sample P Q) Polynomial.low Polynomial.high K ∧
      Flat j 1 (column P 0) (K*δ) := by
  obtain ⟨M,h,u,v⟩ := fixed_slots j
  obtain ⟨R,_,z⟩ := columns j
  let K := max M (R*A)
  have b : 1 ≤ K := h.trans (le_max_left _ _)
  have c : M ≤ K := le_max_left _ _
  have g : R*A ≤ K := le_max_right _ _
  refine ⟨K,b,?_⟩
  intro P Q δ d r s l
  have a {U : Point → RealJet} {w : ℝ} (p : 0 ≤ w) (k : Order j 1 U (A*w)) (m : Fin 5) :
      Flat j 1 (column U m) (K*w) :=
    (z k m).mono (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right g p)
  exact ⟨fixed_ready r s b (u.mono c) (v.mono c) (fun m =>
    tested_ready m b (a r l.1 m) (a r l.2.1 m) (a s l.2.2 m) r s),a r l.1 0⟩

end

/-! ## A quadratic remainder after division by the square of the amplitude variable -/

section

open Frequency CellFourier Wiener
variable {j k l : ℕ} {A B C δ d : ℝ} {F G : Profile}

open Modulation Modulation.Vertical
variable (x : ℝ) (q : RealJet)

variable {P Q : Point → RealJet} (m : Fin 5) (i : Fin 6)

variable {K : ℝ} (t : 0 ≤ δ) (w : 0 ≤ d)

def force (P : Point → RealJet) : Profile :=
  fun y => check y.2 (base + normalMap y.2 (P y))

def first (P : Point → RealJet) : Profile :=
  fun y => (linear y.2 (P y):ℂ)

def residual (P : Point → RealJet) := (var^2)⁻¹ * (force P - first P)

theorem force_zero : force 0 = 0 := by
  funext y
  simp only [force,Pi.zero_apply,map_zero,add_zero,base_value]

theorem first_zero : first 0 = 0 := by
  funext y
  simp [first,linear,jacReal]

theorem residual_zero : residual 0 = 0 := by
  rw [residual,first_zero,force_zero,sub_zero,mul_zero]

theorem linear_sub (x : ℝ) (v w : RealJet) :
    linear x (v-w) = linear x v - linear x w := by
  simp only [linear,jacReal,Prod.fst_sub,Prod.snd_sub]
  ring

theorem tangent_test (P Q : Point → RealJet) :
    Direction (pull (sample P Q) Polynomial.output) (first P - first Q) := by
  intro y
  simp only [pull,sample,Polynomial.output,vector,Pi.smul_apply,map_smul,Pi.sub_apply,first,
    ← Complex.ofReal_sub,← linear_sub]
  exact check_derivative _ _

theorem divide (z : Estimate j δ d (pull (sample P Q) Polynomial.output) B) :
    Budget j (residual P - residual Q) (B*δ*d) := by
  rw [residual,residual,← mul_sub,sub_sub_sub_comm]
  exact (z.bound (tangent_test P Q)).divide

theorem quadratic_estimate (j : ℕ) (A : ℝ) :
    ∃ K B : ℝ, 1 ≤ K ∧ 0 ≤ B ∧ ∀ {P Q δ d}, 0 ≤ δ → δ ≤ 1 → 0 ≤ d →
      Usable j δ d A P Q →
      Budget j (residual P - residual Q) (B*δ*d) ∧
      ∀ y, ‖(base + normalMap y.2 (P y)).1 - 1‖ ≤ K*δ := by
  obtain ⟨K,k,u⟩ := input_cost j A
  obtain ⟨B,b,l⟩ := uniform_estimate Polynomial.rule (zero_le_one.trans k)
  refine ⟨K,B,k,b,?_⟩
  intro P Q δ d t s w v
  obtain ⟨a,r⟩ := u t w v
  refine ⟨divide (l t s w _ a),fun y => ?_⟩
  rw [Prod.fst_add,show base.1 = 1 by rfl,add_sub_cancel_left]
  exact r.weaken.point y

end

end Departure

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Departure.base_value
#print axioms MigrationGeometry.Carrier.Departure.normal_jac
#print axioms MigrationGeometry.Carrier.Departure.check_derivative
#print axioms MigrationGeometry.Carrier.Departure.col_smooth
#print axioms MigrationGeometry.Carrier.Departure.columns
#print axioms MigrationGeometry.Carrier.Departure.tested_d
#print axioms MigrationGeometry.Carrier.Departure.tested_ready
#print axioms MigrationGeometry.Carrier.Departure.fixed_ready
#print axioms MigrationGeometry.Carrier.Departure.input_cost
#print axioms MigrationGeometry.Carrier.Departure.tangent_test
#print axioms MigrationGeometry.Carrier.Departure.quadratic_estimate
