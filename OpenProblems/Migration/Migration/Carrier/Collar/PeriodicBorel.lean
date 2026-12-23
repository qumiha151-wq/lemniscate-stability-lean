import Migration.Carrier.Collar.BorelWeights
import Mathlib.Analysis.Calculus.SmoothSeries

/-! # Smooth periodic interpolation of unrestricted time derivatives -/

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

def stripe (G : ℕ → ℝ → E) (u : ℕ → ℝ) (k j n : ℕ) (t x : ℝ) :=
  iteratedDeriv k (atom n (u n)) t • iteratedDeriv j (G n) x

structure Expansion (P : ℝ) (G : ℕ → ℝ → E) where
  hp : 0 < P
  cycle : ∀ n, Function.Periodic (G n) P
  smooth : ∀ n, ContDiff ℝ ∞ (G n)
  scale : ℕ → ℝ
  large : ∀ n, 1 ≤ scale n
  bound : ∀ k j, ∃ u : ℕ → ℝ, Summable u ∧ ∀ n t x, ‖stripe G scale k j n t x‖ ≤ u n

theorem expansion (hp : 0 < P) (p : ∀ n, Function.Periodic (G n) P)
    (c : ∀ n, ContDiff ℝ ∞ (G n)) : Nonempty (Expansion P G) := by
  choose U hu using fun n k => (basis_compact n k).exists_bound_of_continuous
    (jet_cont (basis_smooth n) k)
  choose V hv using fun n j => bounded_jet hp (p n) (c n) j
  let M := fun n k j => U n k * V n j
  obtain ⟨w,f,d⟩ := diagonal M
  have pos (n : ℕ) : 0 < w n := zero_lt_one.trans_le (f n)
  refine ⟨⟨hp,p,c,w,f,fun k j => ?_⟩⟩
  let B := fun n => ((w n)^k/(w n)^n) * M n k j
  have u (n : ℕ) (t x : ℝ) : ‖stripe G w k j n t x‖ ≤ B n := by
    have r : 0 ≤ (w n)^k/(w n)^n := div_nonneg (pow_nonneg (pos n).le _) (pow_nonneg (pos n).le _)
    have a := (norm_nonneg _).trans (hu n k (w n*t))
    rw [stripe,norm_smul,atom_formula,norm_mul,Real.norm_eq_abs,abs_of_nonneg r,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hu _ _ _) (hv _ _ _) (norm_nonneg _) a) r
  refine ⟨B,?_,u⟩
  apply Summable.of_norm_bounded_eventually
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_gt_atTop k,eventually_gt_atTop j] with n i l
  rw [Real.norm_eq_abs,abs_of_nonneg ((norm_nonneg _).trans (u n 0 0))]
  have a := (norm_nonneg _).trans (hu n k 0)
  have b := (norm_nonneg _).trans (hv n j 0)
  calc
    B n ≤ (1/w n) * (w n * (1/2)^n) :=
      mul_le_mul (small_power (f n) i) (d n k j i l) (mul_nonneg a b)
        (one_div_pos.mpr (pos n)).le
    _ = _ := by rw [← mul_assoc,one_div,inv_mul_cancel₀ (pos n).ne',one_mul]

end

/-! ## Differentiation of all mixed Taylor series and their exact traces -/

section
variable {a b h P R r s t x y : ℝ} {n j k l : ℕ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {g : ℝ → E} {G : ℕ → ℝ → E} {X Y : ℝ → ℝ → E}
namespace Expansion
variable [CompleteSpace E] (d : Expansion P G)

def value (k j : ℕ) (t x : ℝ) := ∑' n, stripe G d.scale k j n t x

theorem converges (k j : ℕ) (t x : ℝ) : Summable (fun n => stripe G d.scale k j n t x) := by
  obtain ⟨u,h,b⟩ := d.bound k j
  exact h.of_norm_bounded fun n => b n t x

theorem cont (k j : ℕ) : Continuous (Function.uncurry (d.value k j)) := by
  obtain ⟨u,h,b⟩ := d.bound k j
  apply continuous_tsum (f:=fun n (z : ℝ×ℝ) => stripe G d.scale k j n z.1 z.2) _ h
    (fun n z => b n z.1 z.2)
  intro n
  exact ((jet_cont (atom_smooth n (d.scale n)) k).comp continuous_fst).smul
    ((jet_cont (d.smooth n) j).comp continuous_snd)

omit [CompleteSpace E] in
theorem periodic (k j : ℕ) (t : ℝ) : Function.Periodic (d.value k j t) P := by
  intro x
  exact tsum_congr fun n => by rw [stripe,stripe,spatial_cycle (d.cycle n) j x]

omit [CompleteSpace E] in
theorem matches_at_zero (k : ℕ) : d.value k 0 0 = G k := by
  funext x
  unfold value
  rw [tsum_eq_single k]
  · simp [stripe,atom_zero k k (d.large k)]
  intro n h
  simp [stripe,atom_zero n k (d.large n),h]

theorem dt (k j : ℕ) (t x : ℝ) :
    HasDerivAt (fun s => d.value k j s x) (d.value (k+1) j t x) t := by
  obtain ⟨u,h,b⟩ := d.bound (k+1) j
  exact hasDerivAt_tsum (g:=fun n s => stripe G d.scale k j n s x)
    (g':=fun n s => stripe G d.scale (k+1) j n s x) h
    (fun n s => (jet_rate (atom_smooth n (d.scale n)) k s).smul_const _)
    (fun n s => b n s x) (d.converges k j 0 x) t

theorem dx (k j : ℕ) (t x : ℝ) :
    HasDerivAt (d.value k j t) (d.value k (j+1) t x) x := by
  obtain ⟨u,h,b⟩ := d.bound k (j+1)
  exact hasDerivAt_tsum (g:=fun n => stripe G d.scale k j n t)
    (g':=fun n => stripe G d.scale k (j+1) n t) h
    (fun n y => (jet_rate (d.smooth n) j y).const_smul _)
    (fun n y => b n t y) (d.converges k j t 0) x

end Expansion

end

/-! ## Periodic Borel interpolation without growth assumptions -/

section
variable {a b h P R r s t x y : ℝ} {n j k l : ℕ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {g : ℝ → E} {G : ℕ → ℝ → E} {X Y : ℝ → ℝ → E}

open ArcGauge Smoothing

/-- Smooth spatial slices with jointly continuous derivatives of every order. -/
def Spatial (X : ℝ → ℝ → E) : Prop := ∀ a b j, Slab a b j X

theorem Spatial.smooth (d : Spatial X) (t : ℝ) : ContDiff ℝ ∞ (X t) :=
  contDiff_infty.mpr fun j => (d t t j).slices t ⟨le_rfl,le_rfl⟩

variable [CompleteSpace E]

namespace Expansion
variable (d : Expansion P G)

theorem spatial (k j : ℕ) : Spatial (d.value k j) := by
  intro a b l
  have c (j : ℕ) : Continuous (family a b (d.value k j)) :=
    (d.cont k j).comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  induction l generalizing j with
  | zero => exact slab_zero (c j)
  | succ l ih => exact slab_succ (c j) (fun t _ => d.dx k j t) (ih (j+1))

theorem rows (a b : ℝ) (k j : ℕ) : Rows a b j (d.value k 0) := by
  induction j generalizing k with
  | zero => exact start_rows (fun _ _ _ _ => d.spatial k 0 ..)
  | succ j ih => exact (ih k).gain (ih (k+1)) (fun t _ => d.dt k 0 t)

theorem smooth_value (k : ℕ) : ContDiff ℝ ∞ (Function.uncurry (d.value k 0)) :=
  contDiff_iff_contDiffAt.mpr fun z =>
    Rows.finish (d.rows (z.1-1) (z.1+1) k) ⟨sub_one_lt _,lt_add_one _⟩ z.2

theorem time_jet (k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun t => d.value 0 0 t x) = fun t => d.value k 0 t x := by
  induction k with
  | zero => rw [iteratedDeriv_zero]
  | succ k ih =>
    rw [iteratedDeriv_succ,ih]
    exact funext fun t => (d.dt k 0 t x).deriv

end Expansion

/-- Periodic Borel interpolation. The input has no bounds as the order grows. -/
theorem periodic_borel (hp : 0 < P) (p : ∀ n, Function.Periodic (G n) P)
    (c : ∀ n, ContDiff ℝ ∞ (G n)) :
    ∃ X : ℝ → ℝ → E, ContDiff ℝ ∞ (Function.uncurry X) ∧
      (∀ t, Function.Periodic (X t) P) ∧
      ∀ k x, iteratedDeriv k (fun t => X t x) 0 = G k x := by
  obtain ⟨d⟩ := expansion hp p c
  exact ⟨d.value 0 0,d.smooth_value 0,d.periodic 0 0,
    fun k x => by simp only [d.time_jet,d.matches_at_zero]⟩

end

end Collar

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Collar.expansion
#print axioms MigrationGeometry.Carrier.Collar.Expansion.matches_at_zero
#print axioms MigrationGeometry.Carrier.Collar.Expansion.dt
#print axioms MigrationGeometry.Carrier.Collar.Expansion.dx
#print axioms MigrationGeometry.Carrier.Collar.periodic_borel
#print axioms MigrationGeometry.Carrier.Collar.Expansion.spatial
