import Migration.Carrier.TimeFourier.FastSpectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.LinearCombination

/-! # Odd frequencies and positivity for all decreasing cutoffs -/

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

def mode (i : ℕ) : ℝ := 2*i+1
def rate (i : ℕ) := mode i ^ 2 - 1

theorem mode_ge (i : ℕ) : 1 ≤ mode i := by
  unfold mode
  linarith [Nat.cast_nonneg (α:=ℝ) i]

theorem mode_pos (i : ℕ) : 0 < mode i := zero_lt_one.trans_le (mode_ge i)
theorem mode_mono : Monotone mode := fun _ _ h => by unfold mode; gcongr

theorem mode_bound (h : i∈range m) : mode i ≤ 2*m := by
  have w : (i:ℝ)+1 ≤ m := by exact_mod_cast (mem_range.mp h)
  unfold mode
  linarith

theorem rate_zero : rate 0=0 := by norm_num [rate,mode]
theorem rate_nonneg (i : ℕ) : 0≤rate i := by
  apply sub_nonneg.mpr
  exact one_le_pow₀ (mode_ge i)

theorem rate_mono : Monotone rate := by
  intro i j h
  exact sub_le_sub (pow_le_pow_left₀ (mode_pos _).le (mode_mono h) 2) le_rfl

theorem rate_gap (h : 0 < i) : 8 ≤ rate i := by
  have w : (8:ℝ) = rate 1 := by norm_num [rate,mode]
  rw [w]
  exact rate_mono h

theorem sum_mode (m : ℕ) : ∑ i ∈ range m, mode i = (m:ℝ)^2 := by
  induction m with
  | zero => simp
  | succ m h =>
    rw [sum_range_succ,h,mode,Nat.cast_succ]
    ring

/-- The estimates only require a nonincreasing cutoff with a plateau. -/
structure Band where
  m : ℕ
  pos : 0 < m
  a : ℕ → ℝ
  mono : Antitone a
  unit : ∀ i, 2*i < m → a i=1
  stop : ∀ i, m ≤ i → a i=0

namespace Band
variable (B : Band)

def L := ∑ i ∈ range B.m, mode i * B.a i
theorem first : B.a 0 = 1 := B.unit _ (by simpa using B.pos)
theorem nonneg (i : ℕ) : 0 ≤ B.a i := by
  rw [←B.stop (max B.m i) (le_max_left ..)]
  exact B.mono (le_max_right ..)

theorem le (i : ℕ) : B.a i ≤ 1 := (B.mono (Nat.zero_le i)).trans_eq B.first

theorem L_upper : B.L ≤ (B.m:ℝ)^2 := by
  rw [L,←sum_mode]
  exact sum_le_sum fun i _ => mul_le_of_le_one_right (mode_pos _).le (B.le i)

theorem L_lower : (B.m:ℝ)^2/4 ≤ B.L := by
  let h := (B.m+1)/2
  have p := B.pos
  have k : (B.m:ℝ) ≤ 2*h := by exact_mod_cast (show B.m≤2*h by unfold h; omega)
  calc
    _ ≤ (h:ℝ)^2 := by nlinarith [Nat.cast_nonneg (α:=ℝ) B.m]
    _ = ∑ i ∈ range h, mode i * B.a i := by
      rw [←sum_mode]
      apply sum_congr rfl
      intro i hi
      rw [B.unit, mul_one]
      rw [Finset.mem_range] at hi
      unfold h at hi
      omega
    _ ≤ B.L := sum_le_sum_of_subset_of_nonneg
      (range_mono (show h≤B.m by unfold h; omega)) fun i _ _ =>
        mul_nonneg (mode_pos i).le (B.nonneg i)

theorem L_pos : 0<B.L := by
  have w := B.pos
  exact lt_of_lt_of_le (by positivity) B.L_lower

end Band

end

/-! ## A smooth cutoff and positivity for every decreasing odd sine sum -/

section
open Finset
variable {i j m : ℕ} {q t r D e : ℝ}

def cutoff (x : ℝ) := Real.smoothTransition (2-x)

theorem cutoff_mono : Antitone cutoff := by
  intro x y h
  exact Real.smoothTransition.monotone (sub_le_sub le_rfl h)

theorem cutoff_smooth : ContDiff ℝ ∞ cutoff :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

theorem cutoff_unit (h : r≤1) : cutoff r = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith : 1≤2-r)

theorem cutoff_stop (h : 2≤r) : cutoff r = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith : 2-r≤0)

def smoothBand (m : ℕ) (p : 0 < m) : Band where
  m := m
  pos := p
  a i := cutoff (mode i / m)
  mono := fun _ _ h => cutoff_mono (div_le_div_of_nonneg_right (mode_mono h) (by positivity))
  unit := by
    intro i h
    apply cutoff_unit
    rw [div_le_iff₀ (by positivity),one_mul,mode]
    exact_mod_cast h
  stop := by
    intro i h
    apply cutoff_stop
    rw [le_div_iff₀ (by positivity),mode]
    have v : (m:ℝ) ≤ i := by exact_mod_cast h
    linarith

theorem twice_sine (i : ℕ) (q : ℝ) :
    2*sin q*sin (mode i*q) = cos (2*i*q) - cos (2*↑(i+1:ℕ)*q) := by
  rw [two_mul_sin_mul_sin,mode,Nat.cast_add,Nat.cast_one,
    show q-(2*(i:ℝ)+1)*q = -(2*i*q) by ring,cos_neg,
    show q+(2*(i:ℝ)+1)*q = 2*((i:ℝ)+1)*q by ring]

theorem abel (c : ℕ → ℝ) (d : Antitone c) (m : ℕ) (q : ℝ) :
    c m * (1-cos (2*m*q)) ≤
      2 * sin q * ∑ i ∈ range m, c i * sin (mode i * q) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have a := mul_le_mul_of_nonneg_right (d (Nat.le_succ m))
      (sub_nonneg.mpr (cos_le_one (2*↑(m+1:ℕ)*q)))
    rw [sum_range_succ,mul_add,mul_left_comm _ (c m),twice_sine]
    linarith only [ih,a]

theorem odd_sum_nonneg (c : ℕ → ℝ) (d : Antitone c) (p : ∀ i, 0≤c i)
    (m : ℕ) (h : q∈Ioo 0 π) :
    0 ≤ ∑ i ∈ range m, c i * sin (mode i*q) := by
  have w := (mul_nonneg (p m) (sub_nonneg.mpr (cos_le_one _))).trans (abel c d m q)
  exact nonneg_of_mul_nonneg_right w (mul_pos (by norm_num)
    (sin_pos_of_pos_of_lt_pi h.1 h.2))

end

end SlowHeat

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.SlowHeat.Band.L_lower
#print axioms MigrationGeometry.Carrier.SlowHeat.Band.L_upper
#print axioms MigrationGeometry.Carrier.SlowHeat.odd_sum_nonneg
#print axioms MigrationGeometry.Carrier.SlowHeat.abel
