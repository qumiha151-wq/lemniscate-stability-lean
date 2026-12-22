import Migration.Carrier.CellFourier.MovingCellInverse

/-! # Long-period evaluation of continuous paths and moving-frame matrices -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace CellFourier

section

open Frequency Evolution LongPeriod
variable {a b : ℝ} {N : ℤ} {j k : ℕ} {p q : ℤ → Paths a b}
  {f g : ℝ → ℝ → ℂ} (τ : Icc a b) (x : ℝ)

def value (N : ℤ) (p : ℤ → Paths a b) (τ : Icc a b) (x : ℝ) :=
  ∑' i, p i τ * tone (waveNo N i) x

theorem value_sum (s : OrderSum (weight N) j p) :
    HasSum (fun i => p i τ * tone (waveNo N i) x) (value N p τ x) :=
  (absolute_terms s τ x).of_norm.hasSum

theorem value_bound (s : OrderSum (weight N) j p) :
    ‖value N p τ x‖ ≤ orderNorm (weight N) j p := by
  apply (norm_tsum_le_tsum_norm (absolute_terms s τ x)).trans
  apply (absolute_terms s τ x).tsum_le_tsum _ s
  intro i
  rw [norm_mul,tone_norm,mul_one]
  exact (ContinuousMap.norm_coe_le_norm _ _).trans
    (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (weight_one ..)))

theorem value_smul (p : ℤ → Paths a b) (r : ℂ) :
    value N (r • p) τ x = r * value N p τ x := by
  simp only [value,Pi.smul_apply,ContinuousMap.smul_apply,smul_eq_mul,mul_assoc,tsum_mul_left]

theorem value_add (s : OrderSum (weight N) j p) (t : OrderSum (weight N) k q) :
    value N (p+q) τ x = value N p τ x + value N q τ x := by
  apply HasSum.tsum_eq
  apply ((value_sum τ x s).add (value_sum τ x t)).congr_fun
  intro n
  rw [Pi.add_apply,ContinuousMap.add_apply,add_mul]

theorem value_sub (s : OrderSum (weight N) j p) (t : OrderSum (weight N) k q) :
    value N (p-q) τ x = value N p τ x - value N q τ x := by
  apply HasSum.tsum_eq
  apply ((value_sum τ x s).sub (value_sum τ x t)).congr_fun
  intro n
  rw [Pi.sub_apply,ContinuousMap.sub_apply,sub_mul]

theorem Represents.eval (h : Represents N p f) : value N p τ x = f τ x :=
  (h τ x).tsum_eq

theorem value_finite {I : Type*} [Fintype I] {P : I → ℤ → Paths a b}
    (s : ∀ i, OrderSum (weight N) j (P i)) :
    value N (∑ i, P i) τ x = ∑ i, value N (P i) τ x := by
  apply HasSum.tsum_eq
  apply (hasSum_sum (s:=Finset.univ) (fun i _ => value_sum τ x (s i))).congr_fun
  intro n
  rw [Finset.sum_apply,ContinuousMap.sum_apply,Finset.sum_mul]

end

/-! ## Point evaluation is multiplicative for the physical convolution -/

section

open Frequency Evolution LongPeriod
variable {a b : ℝ} {N : ℤ} {j k : ℕ} {p q : ℤ → Paths a b}
  {f g : ℝ → ℝ → ℂ} (τ : Icc a b) (x : ℝ)

def field (N : ℤ) (p : ℤ → Paths a b) (t x : ℝ) :=
  if h : t ∈ Icc a b then value N p ⟨t,h⟩ x else 0

theorem field_eq (N : ℤ) (p : ℤ → Paths a b) :
    field N p τ x = value N p τ x := by rw [field,dif_pos τ.property]

theorem represents_field (s : OrderSum (weight N) j p) : Represents N p (field N p) := by
  intro t x
  rw [field_eq]
  exact value_sum t x s

theorem value_times (s : OrderSum (weight N) j p) (t : OrderSum (weight N) j q) :
    value N (times (supTimes a b) p q) τ x = value N p τ x * value N q τ x := by
  rw [(product_value s t (represents_field s) (represents_field t)).eval τ x,field_eq,field_eq]

theorem value_congruence (s : OrderSum (weight N) j p) (h : Represents N q f)
    (t : OrderSum (weight N) j q) :
    value N (times (supTimes a b) q p) τ x = f τ x * value N p τ x := by
  rw [value_times τ x t s,h.eval]

end

/-! ## Slow factors in the long-period physical product -/

section

open Frequency Evolution LongPeriod
variable {a b : ℝ} {N : ℤ} {j k : ℕ} {p q : ℤ → Paths a b}
  {f g : ℝ → ℝ → ℂ} (τ : Icc a b) (x : ℝ)

open PhaseLinear Macro TwoModes
variable {A B σ : ℝ} (d : Dilation A B a b σ) {y z : Slot → Paths a b}

def factorPaths (F : Factor) := d.path ∘ F.coef A B

theorem factor_sum (n : 0 < N) (F : Factor) (j : ℕ) :
    OrderSum (weight N) j (factorPaths d F) := by
  refine (slow_norm n ?_).1
  simp only [OrderSum,factorPaths,Function.comp_apply,d.path_norm]
  exact (F.moment A B j).sum

theorem factor_value (N : ℤ) (F : Factor) :
    value N (factorPaths d F) τ x = F.atTime (σ*τ) ((N:ℝ)⁻¹*x) := by
  have p := F.reg.cyc (σ*τ)
  have s := F.reg.smooth_slice (σ*τ)
  apply HasSum.tsum_eq
  apply (recover p s.continuous (smooth_fast p s).summable_norm ((N:ℝ)⁻¹*x)).congr_fun
  intro m
  rw [tone_scaled]
  rfl

def component (y : Slot → Paths a b) (i : Bool) (m : ℤ) := y (i,m)

def plane (N : ℤ) (y : Slot → Paths a b) (τ : Icc a b) (x : ℝ) : MovingFrame.Vec :=
  fun i => value N (component y i) τ x

theorem plane_add (s : OrderSum (bandSize N) j y) (t : OrderSum (bandSize N) j z) :
    plane N (y+z) τ x = plane N y τ x + plane N z τ x :=
  funext fun i => value_add τ x (component_bound s i).1 (component_bound t i).1

theorem plane_sub (s : OrderSum (bandSize N) j y) (t : OrderSum (bandSize N) j z) :
    plane N (y-z) τ x = plane N y τ x - plane N z τ x :=
  funext fun i => value_sub τ x (component_bound s i).1 (component_bound t i).1

theorem plane_smul (N : ℤ) (y : Slot → Paths a b) (r : ℂ) :
    plane N (r • y) τ x = r • plane N y τ x :=
  funext fun i => value_smul τ x (component y i) r

end

/-! ## Recovering the actual slow matrix on the winding line -/

section

open Frequency Evolution LongPeriod
variable {a b : ℝ} {N : ℤ} {j k : ℕ} {p q : ℤ → Paths a b}
  {f g : ℝ → ℝ → ℂ} (τ : Icc a b) (x : ℝ)

open PhaseLinear Macro TwoModes
variable {A B σ : ℝ} (d : Dilation A B a b σ) {y z : Slot → Paths a b}

theorem row_component (n : 0 < N) (F : MovingFrame.Mat)
    (s : OrderSum (bandSize N) j y) (i k : Bool) (m : ℤ) :
    HasSum (fun l => productRow d (supTimes a b) F y (i,m) (k,l))
      (times (supTimes a b) (factorPaths d (F i k)) (component y k) m) := by
  have r := (times_bound (supTimes a b) (factor_sum d n (F i k) j) (component_bound s k).1).1 m
  apply ((Equiv.subLeft m).hasSum_iff.mpr r).congr_fun
  intro l
  simp only [productRow,MovingFrame.block,pow_zero,one_smul,Function.comp_apply,
    Equiv.subLeft_apply,sub_sub_cancel,factorPaths]

theorem split_mult (n : 0 < N) (F : MovingFrame.Mat) (s : OrderSum (bandSize N) j y)
    (i : Bool) :
    component (mult d (supTimes a b) F y) i =
      times (supTimes a b) (factorPaths d (F i false)) (component y false) +
      times (supTimes a b) (factorPaths d (F i true)) (component y true) := by
  funext m
  have e := (product_sum d (supTimes a b) n F s).1 (i,m)
  have r := e.prod_fiberwise
    (g:=fun k => times (supTimes a b) (factorPaths d (F i k)) (component y k) m)
    (fun k => row_component d n F s i k m)
  have h := r.unique (hasSum_fintype _)
  rw [Fintype.sum_bool,add_comm] at h
  exact h

theorem plane_mult (n : 0 < N) (F : MovingFrame.Mat) (s : OrderSum (bandSize N) j y) :
    plane N (mult d (supTimes a b) F y) τ x =
      MovingFrame.act F (σ*τ) ((N:ℝ)⁻¹*x) (plane N y τ x) := by
  funext i
  have a (k) := factor_sum d n (F i k) j
  have b (k) : OrderSum (weight N) j (component y k) := (component_bound s k).1
  have h (k) := (times_bound (supTimes _ _) (a k) (b k)).2.1
  rw [plane,split_mult d n F s i,value_add τ x (h false) (h true),
    value_times τ x (a false) (b false),value_times τ x (a true) (b true),
    factor_value,factor_value]
  rfl

end

end CellFourier

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.CellFourier.value_bound
#print axioms MigrationGeometry.Carrier.CellFourier.value_finite
#print axioms MigrationGeometry.Carrier.CellFourier.value_times
#print axioms MigrationGeometry.Carrier.CellFourier.factor_value
#print axioms MigrationGeometry.Carrier.CellFourier.plane_add
#print axioms MigrationGeometry.Carrier.CellFourier.plane_mult
