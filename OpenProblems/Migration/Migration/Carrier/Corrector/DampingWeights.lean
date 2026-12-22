import Migration.Carrier.Corrector.NonlinearDifference

/-! # Exponential weights, cancellation of damping and weighted difference estimates -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Corrector

section
open Wiener Comparison Damped
variable {a b K A B H M D S L μ ρ δ : ℝ} {N : ℤ} {i j : ℕ}
  {f g u v W E : Wiener.Field a b}

open Evolution Frequency LongPeriod CellFourier
variable {l : a ≤ b} {α V : Wiener.Field a b} {R : BaseJet a b} {T : Action a b}

theorem time_path_bound (N : ℤ) (j : ℕ) {y : Paths a b}
    (m : 0 ≤ M) (p : ∀ t, ‖y t‖ ≤ M) : Cap N j (fun v : Cylinder a b => y v.1) M := by
  let z : ℤ → Paths a b := fun i => if i = 0 then y else 0
  have e : HasSum (fun i => LongPeriod.weight N i ^ j * ‖z i‖) ‖y‖ := by
    refine (hasSum_ite_eq (0:ℤ) ‖y‖).congr_fun ?_
    intro i
    by_cases b : i = 0 <;> simp [z,b,LongPeriod.weight,waveNo]
  refine ⟨z,e.summable,?_,e.tsum_eq.trans_le ((ContinuousMap.norm_le _ m).mpr p)⟩
  funext w
  apply HasSum.tsum_eq
  refine (hasSum_ite_eq (0:ℤ) (y w.1)).congr_fun ?_
  intro i
  by_cases b : i = 0 <;> simp [z,b,waveNo,tone_zero]

def factor (μ : ℝ) : Wiener.Field a b := fun p => (exp (μ*(p.1.val-a)):ℂ)

theorem factor_bound (N : ℤ) (j : ℕ) (h : 0 ≤ μ) :
    Cap N j (factor (a:=a) (b:=b) μ) (exp (μ*(b-a))) := by
  let y : Paths a b := ⟨fun p => (exp (μ*(p.val-a)):ℂ),by fun_prop⟩
  refine time_path_bound (y:=y) N j (exp_pos _).le ?_
  intro t
  change ‖(exp (μ*(t.val-a)):ℂ)‖ ≤ _
  rw [Complex.norm_of_nonneg (exp_pos _).le,Real.exp_le_exp]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right t.property.2 a) h

theorem weight_bound (N : ℤ) (j : ℕ) (h : 0 ≤ μ) :
    Cap N j (factor (a:=a) (b:=b) (-μ)) 1 := by
  let y : Paths a b := ⟨fun p => (exp (-μ*(p.val-a)):ℂ),by fun_prop⟩
  refine time_path_bound (y:=y) N j zero_le_one ?_
  intro t
  change ‖(exp (-μ*(t.val-a)):ℂ)‖ ≤ _
  rw [Complex.norm_of_nonneg (exp_pos _).le,Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h) (sub_nonneg.mpr t.property.1)

end

/-! ## The exponential substitution preserves spatial jets and cancels damping -/

section
open Wiener Comparison Damped
variable {a b K A B H M D S L μ ρ δ : ℝ} {N : ℤ} {i j : ℕ}
  {f g u v W E : Wiener.Field a b}

open Evolution Frequency LongPeriod CellFourier
variable {l : a ≤ b} {α V : Wiener.Field a b} {R : BaseJet a b} {T : Action a b}

theorem factor_mul (μ : ℝ) : factor (a:=a) (b:=b) (-μ)*factor μ = 1 := by
  funext p
  simp only [Pi.mul_apply,factor,← Complex.ofReal_mul,← Real.exp_add,neg_mul,
    neg_add_cancel,Real.exp_zero,Complex.ofReal_one,Pi.one_apply]

theorem factor_star (μ : ℝ) : star (factor (a:=a) (b:=b) μ) = factor μ := by
  funext p
  change conj (exp (μ*(p.1.val-a)):ℂ) = _
  rw [Complex.conj_ofReal]
  rfl

theorem factor_jet (μ : ℝ) (s : Classical 4 u) (k : i ≤ 4) :
    jet i (factor μ*u) = factor μ*jet i u := by
  funext y
  let r := (exp (μ*(y.1.val-a)):ℂ)
  change iteratedDeriv i (r • Terminal.slice u y.1) y.2 =
    r * iteratedDeriv i (Terminal.slice u y.1) y.2
  exact iteratedDeriv_const_smul ((s y.1).of_le (by exact_mod_cast k)).contDiffAt r

theorem factor_classical (μ : ℝ) (s : Classical 4 u) : Classical 4 (factor μ*u) :=
  fun t => (s t).const_smul (exp (μ*(t.val-a)):ℂ)

theorem factor_time (l : a ≤ b) (μ : ℝ) : Time l (factor μ) (damped μ (factor μ)) := by
  intro t e x
  have m := Ioo_subset_Icc_self e
  have h := ((((hasDerivAt_id' t).sub_const a).const_mul μ).exp).ofReal_comp
  unfold atTime damped factor
  rw [Pi.smul_apply,smul_eq_mul,projIcc_of_mem l m]
  apply HasDerivAt.congr_of_eventuallyEq (h.congr_deriv ?_)
  · filter_upwards [Ioo_mem_nhds e.1 e.2] with r u
    rw [projIcc_of_mem l (Ioo_subset_Icc_self u)]
  simp only [mul_one,Complex.ofReal_mul]
  ring

theorem remove_damping (s : Time l u (f-damped μ u-α*jet 4 u))
    (p : Classical 4 u) :
    Time l (factor μ*u) (factor μ*f-α*jet 4 (factor μ*u)) := by
  convert (factor_time l μ).mul s using 1
  rw [factor_jet μ p le_rfl]
  funext y
  simp only [damped,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

end

/-! ## Undoing the damping in one field and in weighted differences -/

section
open Wiener Comparison Damped
variable {a b K A B H M D S L μ ρ δ : ℝ} {N : ℤ} {i j : ℕ}
  {f g u v W E : Wiener.Field a b}

open Evolution Frequency LongPeriod CellFourier
variable {l : a ≤ b} {α V : Wiener.Field a b} {R : BaseJet a b} {T : Action a b}

variable (o : LinearSolve l N j L μ α T B) (h : 0 ≤ μ) (s : 1 ≤ L)
  (p : Cap N j f M) (q : Cap N j g M) (d : Cap N j (f-g) D)

def adjusted (μ : ℝ) (T : Action a b) (f : Wiener.Field a b) := factor μ*T f

def swell (a b μ : ℝ) := exp (μ*(b-a))

theorem gain_small (s : 1 ≤ L) (i : ℕ) : gain L i ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ s)

include o p
theorem adjusted_classical : Classical 4 (adjusted μ T f) := factor_classical μ (o.regular p)

theorem adjusted_time :
    Time l (adjusted μ T f) (factor μ*f-α*jet 4 (adjusted μ T f)) :=
  remove_damping (o.equation p) (o.regular p)

theorem adjusted_start : Vanishes l (adjusted μ T f) := by
  intro x; rw [adjusted,Pi.mul_apply,o.initial p,mul_zero]

include h s in
theorem adjusted_bound (k : i ≤ 4) :
    Cap N j (jet i (adjusted μ T f)) (swell a b μ * (B*M)) := by
  rw [adjusted,factor_jet μ (o.regular p) k]
  have e := o.bound p
  exact (factor_bound N j h).mul
    ((e i k).enlarge (mul_le_of_le_one_left e.nn (gain_small s i)))

include q
theorem weighted_jet (k : i ≤ 4) :
    factor (-μ)*(jet i (adjusted μ T f)-jet i (adjusted μ T g)) =
      jet i (T f-T g) := by
  rw [adjusted,adjusted,factor_jet μ (o.regular p) k,factor_jet μ (o.regular q) k,
    ← mul_sub,← mul_assoc,factor_mul,one_mul,jet_sub (o.regular p) (o.regular q) k]

end

end Corrector

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Corrector.factor_bound
#print axioms MigrationGeometry.Carrier.Corrector.weight_bound
#print axioms MigrationGeometry.Carrier.Corrector.factor_jet
#print axioms MigrationGeometry.Carrier.Corrector.remove_damping
#print axioms MigrationGeometry.Carrier.Corrector.adjusted_time
#print axioms MigrationGeometry.Carrier.Corrector.adjusted_bound
#print axioms MigrationGeometry.Carrier.Corrector.weighted_jet
