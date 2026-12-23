import Migration.Carrier.Smoothing.JointRegularity
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # Compact Taylor terms and simultaneous bounds for lower orders -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Collar

section
variable {a b h P R r s t x y : ℝ} {n j k l : ℕ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {g : ℝ → E} {G : ℕ → ℝ → E} {X Y : ℝ → ℝ → E}

def basis (n : ℕ) (t : ℝ) :=
  (n.factorial:ℝ)⁻¹ * (t^n * Real.smoothTransition (2-t^2))

theorem basis_smooth (n : ℕ) : ContDiff ℝ ∞ (basis n) :=
  contDiff_const.mul ((contDiff_id.pow n).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2))))

theorem basis_near (n : ℕ) :
    basis n =ᶠ[𝓝 0] (fun t => (n.factorial:ℝ)⁻¹ * t^n) := by
  filter_upwards [Ioo_mem_nhds (by norm_num : (-1:ℝ) < 0) zero_lt_one] with t i
  rw [basis,Real.smoothTransition.one_of_one_le (by nlinarith [i.1,i.2]),mul_one]

theorem basis_jet (n k : ℕ) :
    iteratedDeriv k (basis n) 0 = if n = k then 1 else 0 := by
  rw [EventuallyEq.iteratedDeriv_eq k (basis_near n),iteratedDeriv_const_mul_field,
    iteratedDeriv_pow]
  rcases lt_trichotomy n k with i|rfl|i
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr i,if_neg i.ne]
    simp
  · have a : (n.factorial:ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
    simp [Nat.descFactorial_self,a]
  · rw [zero_pow (Nat.sub_pos_of_lt i).ne',if_neg i.ne']
    simp

theorem basis_compact (n k : ℕ) : HasCompactSupport (iteratedDeriv k (basis n)) := by
  induction k with
  | zero =>
    rw [iteratedDeriv_zero]
    apply HasCompactSupport.intro (isCompact_Icc (a:=(-2:ℝ)) (b:=2))
    intro t i
    have d : 2-t^2 ≤ 0 := by
      by_contra! v
      exact i ⟨by nlinarith,by nlinarith⟩
    simp [basis,Real.smoothTransition.zero_of_nonpos d]
  | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv

def atom (n : ℕ) (r t : ℝ) := (r^n)⁻¹ * basis n (r*t)

theorem atom_smooth (n : ℕ) (r : ℝ) : ContDiff ℝ ∞ (atom n r) :=
  contDiff_const.mul ((basis_smooth n).comp (contDiff_const.mul contDiff_id))

theorem atom_formula (n k : ℕ) (r t : ℝ) :
    iteratedDeriv k (atom n r) t = (r^k/r^n) * iteratedDeriv k (basis n) (r*t) := by
  unfold atom
  rw [iteratedDeriv_const_mul_field,iteratedDeriv_comp_const_mul
    ((basis_smooth n).of_le (show (k:WithTop ℕ∞) ≤ ∞ from WithTop.coe_le_coe.mpr le_top))]
  ring

theorem atom_zero (n k : ℕ) (hr : 1 ≤ r) :
    iteratedDeriv k (atom n r) 0 = if n = k then 1 else 0 := by
  rw [atom_formula,mul_zero,basis_jet]
  split
  · subst k
    rw [div_self (pow_ne_zero _ (zero_lt_one.trans_le hr).ne'),one_mul]
  · exact mul_zero _

end

/-! ## One scale per order from finitely many derivative bounds -/

section
variable {a b h P R r s t x y : ℝ} {n j k l : ℕ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {g : ℝ → E} {G : ℕ → ℝ → E} {X Y : ℝ → ℝ → E}

theorem spatial_cycle (p : Function.Periodic g P) (j : ℕ) :
    Function.Periodic (iteratedDeriv j g) P := by
  have e : (fun x => g (x+P)) = g := funext p
  have h := iteratedDeriv_comp_add_const j g P
  rw [e] at h
  exact fun x => (congrFun h x).symm

theorem jet_cont (c : ContDiff ℝ ∞ g) (j : ℕ) : Continuous (iteratedDeriv j g) :=
  c.continuous_iteratedDeriv j (WithTop.coe_le_coe.mpr le_top)

theorem jet_rate (c : ContDiff ℝ ∞ g) (j : ℕ) (x : ℝ) :
    HasDerivAt (iteratedDeriv j g) (iteratedDeriv (j+1) g x) x := by
  rw [iteratedDeriv_succ]
  exact (c.differentiable_iteratedDeriv j (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top _)) x).hasDerivAt

theorem bounded_jet (hp : 0 < P) (p : Function.Periodic g P)
    (c : ContDiff ℝ ∞ g) (j : ℕ) :
    ∃ C : ℝ, ∀ x, ‖iteratedDeriv j g x‖ ≤ C := by
  obtain ⟨C,h⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=0+P)).exists_bound_of_continuousOn
    (jet_cont c j).continuousOn
  refine ⟨C,fun x => ?_⟩
  obtain ⟨y,hy,e⟩ := (spatial_cycle p j).exists_mem_Ico hp x 0
  rw [e]
  exact h y (Ico_subset_Icc_self hy)

/-- Choose a single scale for each order. Only finitely many constraints
are imposed on any one choice. -/
theorem diagonal (M : ℕ → ℕ → ℕ → ℝ) :
    ∃ r : ℕ → ℝ, (∀ n, 1 ≤ r n) ∧
      ∀ n k j, k < n → j < n → M n k j ≤ r n * (1/2)^n := by
  have e (n : ℕ) : ∃ s : ℝ, 1 ≤ s ∧
      ∀ k j, k < n → j < n → M n k j ≤ s * (1/2)^n := by
    obtain ⟨C,b⟩ := Finite.bddAbove_range
      (fun z : Fin (n+1) × Fin (n+1) => M n z.1 z.2 / (1/2)^n)
    refine ⟨max 1 C,le_max_left ..,fun k j ik ij => ?_⟩
    apply (div_le_iff₀ (by positivity : (0:ℝ) < (1/2)^n)).mp
    apply le_trans _ (le_max_right ..)
    exact b ⟨(⟨k,Nat.lt_succ_of_lt ik⟩,⟨j,Nat.lt_succ_of_lt ij⟩),rfl⟩
  choose r b v using e
  exact ⟨r,b,v⟩

theorem small_power (hr : 1 ≤ r) (i : k < n) : r^k/r^n ≤ 1/r := by
  have h := zero_lt_one.trans_le hr
  rw [div_le_div_iff₀ (by positivity) h,one_mul,←pow_succ]
  exact pow_le_pow_right₀ hr i

end

end Collar

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Collar.atom_zero
#print axioms MigrationGeometry.Carrier.Collar.basis_compact
#print axioms MigrationGeometry.Carrier.Collar.bounded_jet
#print axioms MigrationGeometry.Carrier.Collar.diagonal
