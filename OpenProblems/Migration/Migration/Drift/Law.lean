import Migration.Drift.Average
import Migration.Drift.Integration

/-! The two linear evolutions and the universal factor of two. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Drift
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

section

open MeasureTheory Real
open scoped Interval

/-- The two-time linear evolution of the profile's second derivative,
and the heat slope and second density coefficient at biharmonic age zero.

Time is extended continuously to the left for convenience. All equations
in time are imposed only in the positive direction. The exponential estimate
is required only for u. Other indicated fields have uniform bounds. -/
structure Cell where
  L : ℝ
  pos : 0 < L
  u : ℝ → ℝ → ℝ → ℝ
  ux : ℝ → ℝ → ℝ → ℝ
  uxx : ℝ → ℝ → ℝ → ℝ
  uxxx : ℝ → ℝ → ℝ → ℝ
  u4 : ℝ → ℝ → ℝ → ℝ
  z : ℝ → ℝ → ℝ
  v : ℝ → ℝ → ℝ
  vx : ℝ → ℝ → ℝ
  vxx : ℝ → ℝ → ℝ
  spatial : ∀ t s, 0 ≤ t → 0 ≤ s → Spatial L (u t s) (ux t s) (uxx t s) (uxxx t s) (u4 t s)
  slice : ∀ t, 0 ≤ t → DensitySlice L (u t 0) (z t) (v t) (vx t) (vxx t)
  heat : ∀ t s, 0 < t → 0 ≤ s → ∀ x, HasDerivAt (fun y => u y s x) (uxx t s x) t
  second : ∀ t s, 0 < t → 0 ≤ s → ∀ x, HasDerivAt (fun y => uxx y s x) (u4 t s x) t
  biharmonic : ∀ t s, 0 ≤ t → 0 < s → ∀ x, HasDerivAt (fun y => u t y x) (-u4 t s x) s
  backward : ∀ t, 0 < t → ∀ x, HasDerivAt (fun y => v y x)
    (-vxx t x + 2 * u t 0 x ^ 2 + 2 * z t x * ux t 0 x) t
  cu : Continuous (fun p : ℝ × ℝ × ℝ => u p.1 p.2.1 p.2.2)
  cx : Continuous (fun p : ℝ × ℝ => ux p.1 0 p.2)
  cxx : Continuous (fun p : ℝ × ℝ × ℝ => uxx p.1 p.2.1 p.2.2)
  c4 : Continuous (fun p : ℝ × ℝ × ℝ => u4 p.1 p.2.1 p.2.2)
  cz : Continuous (fun p : ℝ × ℝ => z p.1 p.2)
  cv : Continuous (fun p : ℝ × ℝ => v p.1 p.2)
  cvxx : Continuous (fun p : ℝ × ℝ => vxx p.1 p.2)
  C : ℝ
  nonneg : 0 ≤ C
  bu : ∀ t s, 0 ≤ t → 0 ≤ s → ∀ x, |u t s x| ≤ C * exp (-t) * exp (-s)
  bxx : ∀ t s, 0 ≤ t → 0 ≤ s → ∀ x, |uxx t s x| ≤ C
  b4 : ∀ t s, 0 ≤ t → 0 ≤ s → ∀ x, |u4 t s x| ≤ C
  bv : ∀ t, 0 ≤ t → ∀ x, |v t x| ≤ C

namespace Cell
variable (p : Cell)

def J (t s : ℝ) := avg p.L (fun x => p.u t s x ^ 3)
def R (t s : ℝ) := avg p.L (fun x => 3 * p.u t s x ^ 2 * p.uxx t s x)
def S (t s : ℝ) := avg p.L (fun x => -3 * p.u t s x ^ 2 * p.u4 t s x)
def A (t : ℝ) := avg p.L (fun x => p.v t x * p.u t 0 x)
def early (t : ℝ) := avg p.L (fun x => (p.v t x - p.z t x ^ 2) * p.u t 0 x)

/-- Unreduced early and late cubic means as genuine improper integrals. -/
def P₃ := -2 * mass p.early
def Q₃ := -(1/2:ℝ) * mass (p.J 0)

theorem early_eq {t : ℝ} (ht : 0 ≤ t) : p.early t = p.A t :=
  drop_slope_square (p.spatial t 0 ht le_rfl) (p.slice t ht)

theorem hP : p.P₃ = -2 * mass p.A := by
  unfold P₃ mass
  congr 1
  exact integral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioi
    fun t ht => p.early_eq (le_of_lt ht))

theorem horizontal {f : ℝ → ℝ → ℝ → ℝ}
    (h : Continuous (fun r : ℝ × ℝ × ℝ => f r.1 r.2.1 r.2.2)) (s : ℝ) :
    Continuous (fun r : ℝ × ℝ => f r.1 s r.2) :=
  h.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))

theorem vertical {f : ℝ → ℝ → ℝ → ℝ}
    (h : Continuous (fun r : ℝ × ℝ × ℝ => f r.1 r.2.1 r.2.2)) (t : ℝ) :
    Continuous (fun r : ℝ × ℝ => f t r.1 r.2) :=
  h.comp (continuous_const.prodMk continuous_id)

end Cell

end

section

namespace Cell
variable (p : Cell)

theorem time (s : ℝ) (hs : 0 < s) (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun y => p.J y s) (p.R t s) t := by
  have cu := horizontal p.cu s
  have ch := horizontal p.cxx s
  refine avg_deriv (f := fun y x => p.u y s x ^ 3)
    (df := fun y x => 3 * p.u y s x ^ 2 * p.uxx y s x)
    p.pos ht (cu.pow 3) (by fun_prop) ?_
  intro a ha x
  convert (p.heat a s ha hs.le x).pow 3 using 1
  all_goals rfl

theorem fourth (t : ℝ) (ht : 0 ≤ t) (s : ℝ) (hs : 0 < s) :
    HasDerivAt (p.J t) (p.S t s) s := by
  have cu := vertical p.cu t
  have cc := vertical p.c4 t
  refine avg_deriv (f := fun y x => p.u t y x ^ 3)
    (df := fun y x => -3 * p.u t y x ^ 2 * p.u4 t y x)
    p.pos hs (cu.pow 3) (by fun_prop) ?_
  intro a ha x
  convert (p.biharmonic t a ht ha x).pow 3 using 1
  all_goals first | rfl | norm_num

theorem mixed (s : ℝ) (hs : 0 < s) (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun y => p.R y s) (-2 * p.S t s) t := by
  have cu := horizontal p.cu s
  have ch := horizontal p.cxx s
  have cc := horizontal p.c4 s
  rw [S, ← cubic_flux (p.spatial t s ht.le hs.le)]
  refine avg_deriv (f := fun y x => 3 * p.u y s x ^ 2 * p.uxx y s x)
    (df := fun y x => 6 * p.u y s x * p.uxx y s x ^ 2 + 3 * p.u y s x ^ 2 * p.u4 y s x)
    p.pos ht (by fun_prop) (by fun_prop) ?_
  intro a ha x
  convert (((p.heat a s ha hs.le x).pow 2).const_mul 3).mul (p.second a s ha hs.le x) using 1
  all_goals first | rfl | (norm_num; ring)

theorem density (t : ℝ) (ht : 0 < t) :
    HasDerivAt p.A (p.J t 0) t := by
  have cu := horizontal p.cu 0
  have ch := horizontal p.cxx 0
  have cv := p.cv
  have cz := p.cz
  have cvxx := p.cvxx
  have cx := p.cx
  rw [J, ← density_flux (p.spatial t 0 ht.le le_rfl) (p.slice t ht.le)]
  refine avg_deriv (f := fun y x => p.v y x * p.u y 0 x)
    (df := fun y x => (-p.vxx y x + 2 * p.u y 0 x ^ 2 + 2 * p.z y x * p.ux y 0 x) *
        p.u y 0 x + p.v y x * p.uxx y 0 x)
    p.pos ht (cv.mul cu) (by fun_prop) ?_
  intro a ha x
  exact (p.backward a ha x).mul (p.heat a 0 ha le_rfl x)

end Cell

end

section

open MeasureTheory Real
open scoped Interval

namespace Cell
variable (p : Cell)

theorem ub {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (x : ℝ) : |p.u t s x| ≤ p.C :=
  (p.bu t s ht hs x).trans ((mul_le_of_le_one_right (mul_nonneg p.nonneg
    (Real.exp_pos _).le) (exp_le_one hs)).trans (mul_le_of_le_one_right p.nonneg (exp_le_one ht)))

theorem cubic_bound {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (x : ℝ) :
    |p.u t s x ^ 3| ≤ p.C ^ 3 * exp (-t) * exp (-s) := by
  rw [abs_pow, pow_succ]
  have h := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (p.ub ht hs x) 2)
    (p.bu t s ht hs x) (abs_nonneg _) (sq_nonneg _)
  exact h.trans_eq (by ring)

theorem mixed_bound {t s c w : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (x : ℝ)
    (hw : |w| ≤ p.C) :
    |c * p.u t s x ^ 2 * w| ≤ |c| * p.C ^ 3 * exp (-t) * exp (-s) := by
  have hC := p.nonneg
  have h := mul_le_mul (mul_le_mul_of_nonneg_left
    (mul_le_mul (p.bu t s ht hs x) (p.ub ht hs x) (abs_nonneg _) (by positivity)) (abs_nonneg c)) hw
      (abs_nonneg _) (by positivity)
  rw [abs_mul, abs_mul, abs_pow, pow_two]
  exact h.trans_eq (by ring)

theorem kernel_J : Kernel p.J := by
  have hC := p.nonneg
  refine ⟨fun t => ?_,fun s => ?_,p.C^3,by positivity,fun t s ht hs =>
    avg_bound p.pos (p.cubic_bound ht hs)⟩
  · exact continuous_avg (f := fun s x => p.u t s x ^ 3) ((vertical p.cu t).pow 3) _
  · exact continuous_avg (f := fun t x => p.u t s x ^ 3) ((horizontal p.cu s).pow 3) _

theorem kernel_R : Kernel p.R := by
  have hC := p.nonneg
  refine ⟨fun t => ?_,fun s => ?_,|(3:ℝ)| * p.C^3,by positivity,fun t s ht hs =>
    avg_bound p.pos fun x => p.mixed_bound ht hs x (p.bxx t s ht hs x)⟩
  · exact continuous_avg (f := fun s x => 3 * p.u t s x ^ 2 * p.uxx t s x)
      ((continuous_const.mul ((vertical p.cu t).pow 2)).mul (vertical p.cxx t)) _
  · exact continuous_avg (f := fun t x => 3 * p.u t s x ^ 2 * p.uxx t s x)
      ((continuous_const.mul ((horizontal p.cu s).pow 2)).mul (horizontal p.cxx s)) _

theorem kernel_S : Kernel p.S := by
  have hC := p.nonneg
  refine ⟨fun t => ?_,fun s => ?_,|(-3:ℝ)| * p.C^3,by positivity,fun t s ht hs =>
    avg_bound p.pos fun x => p.mixed_bound ht hs x (p.b4 t s ht hs x)⟩
  · exact continuous_avg (f := fun s x => -3 * p.u t s x ^ 2 * p.u4 t s x)
      ((continuous_const.mul ((vertical p.cu t).pow 2)).mul (vertical p.c4 t)) _
  · exact continuous_avg (f := fun t x => -3 * p.u t s x ^ 2 * p.u4 t s x)
      ((continuous_const.mul ((horizontal p.cu s).pow 2)).mul (horizontal p.c4 s)) _

theorem decay_A : Decay p.A := by
  refine ⟨continuous_avg (f := fun t x => p.v t x * p.u t 0 x)
    (p.cv.mul (horizontal p.cu 0)) _, p.C^2, sq_nonneg _, ?_⟩
  intro t ht
  refine avg_bound p.pos ?_
  intro x
  rw [abs_mul]
  have h := p.bu t 0 ht le_rfl x
  rw [neg_zero, Real.exp_zero, mul_one] at h
  exact (mul_le_mul (p.bv t ht x) h (abs_nonneg _) p.nonneg).trans_eq (by ring)

end Cell

end

section

open MeasureTheory Real
open scoped Interval

namespace Cell
variable (p : Cell)

theorem transport : Transport p.J p.R p.S p.A :=
  ⟨p.kernel_J,p.kernel_R,p.kernel_S,p.decay_A,p.time,p.fourth,p.mixed,p.density⟩

theorem integrals :
    IntegrableOn p.early (Ioi (0:ℝ)) ∧ IntegrableOn (p.J 0) (Ioi (0:ℝ)) := by
  refine ⟨p.decay_A.integrable.congr ?_,(p.kernel_J.section_decay le_rfl).integrable⟩
  exact ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => (p.early_eq (le_of_lt ht)).symm

/-- Universal cubic drift law. No finite frequency or mode-count assumption. -/
theorem factor_two : p.P₃ = -2 * p.Q₃ := by
  rw [p.hP, p.transport.total, Q₃]
  ring

/-- The amount still available after full relaxation is exactly half the first change. -/
theorem remaining : p.P₃ + p.Q₃ = p.P₃ / 2 := by
  linarith [p.factor_two]

theorem sign : 0 < p.P₃ + p.Q₃ ↔ p.Q₃ < 0 := by
  rw [p.factor_two]
  constructor <;> intro h <;> linarith

end Cell

end

end MigrationGeometry.Drift
