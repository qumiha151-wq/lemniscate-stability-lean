import LengthGrowth.TwoEnds.NeumannGain

/-! # Differentiable synthesis of Neumann series on compact time strips -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 420000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows
open Join Quarter Cut Closing
open Real
open LengthGrowth.Inflections
namespace Motion

variable {a : Profile} {R m l w A B C η s t : ℝ} {n : ℤ}
variable {u v : ℝ → ℝ} {d : LowJet}

variable {L : ℝ → ℝ}

variable {x y : Sources}

namespace Neumann

namespace Synthesis
def wave (p : Bool) (x : ℝ) : ℝ := if p then Real.sin x else Real.cos x

def nextCoeff (p : Bool) (c : ℝ → ℕ → ℝ) (t : ℝ) (i : ℕ) : ℝ :=
  if p then nu i * c t i else -(nu i * c t i)

def block (p : Bool) (c : ℝ → ℕ → ℝ) (k : ℕ) (t z : ℝ) : ℝ :=
  ∑ i ∈ octave (2^k), 2*c t i * wave p (nu i*z)

def series (p : Bool) (c : ℝ → ℕ → ℝ) (t z : ℝ) : ℝ :=
  ∑' k, block p c k t z

structure Bound (a T : ℝ) (n : ℕ) (c : ℝ → ℕ → ℝ) (B : ℕ → ℝ) : Prop where
  cont : ∀ i, Continuous (fun t => c t i)
  summable : Summable B
  shell : ∀ k, ∀ t ∈ Icc a T,
    ∑ i ∈ octave (2^k), |nu i ^ n * c t i| ≤ B k

variable {a T : ℝ} {n : ℕ} {c : ℝ → ℕ → ℝ} {B : ℕ → ℝ}

theorem Bound.lower (h : Bound a T n c B) {m : ℕ} (hm : m ≤ n) : Bound a T m c B := by
  refine ⟨h.cont,h.summable,fun k t ht => le_trans ?_ (h.shell k t ht)⟩
  apply Finset.sum_le_sum
  intro i _
  have hξ := nu_ge i
  have hp := zero_le_one.trans hξ
  rw [abs_mul,abs_mul,abs_of_nonneg (pow_nonneg hp m),abs_of_nonneg (pow_nonneg hp n)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hξ hm) (abs_nonneg _)

theorem Bound.step (h : Bound a T (n+1) c B) (p : Bool) :
    Bound a T n (nextCoeff p c) B := by
  refine ⟨?_,h.summable,fun k t ht => le_trans ?_ (h.shell k t ht)⟩
  · intro i
    cases p
    · exact (continuous_const.mul (h.cont i)).neg
    · exact continuous_const.mul (h.cont i)
  apply Finset.sum_le_sum
  intro i _
  cases p <;> simp [nextCoeff,pow_succ,mul_assoc]

theorem Bound.norm (h : Bound a T n c B) (p : Bool) {t : ℝ} (ht : t ∈ Icc a T)
    (k : ℕ) (z : ℝ) : ‖block p c k t z‖ ≤ 2*B k := by
  have hh : ∑ i ∈ octave (2^k), |c t i| ≤ B k := by
    simpa only [pow_zero,one_mul] using (h.lower (Nat.zero_le n)).shell k t ht
  unfold block
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left hh
    (by norm_num : (0:ℝ) ≤ 2)))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  apply mul_le_of_le_one_right (by positivity)
  cases p
  · exact Real.abs_cos_le_one _
  · exact Real.abs_sin_le_one _

theorem Bound.zero (h : Bound a T n c B) (p : Bool) :
    StripZero a T p p (series p c) := by
  constructor
  · refine continuousOn_tsum (f := fun k => Function.uncurry (block p c k))
      ?_ (h.summable.mul_left 2) (fun k x hx => h.norm p hx.1 k x.2)
    intro k
    apply Continuous.continuousOn
    unfold Function.uncurry block
    apply continuous_finsetSum
    intro i _
    have hw : Continuous (wave p) := by
      cases p
      · exact Real.continuous_cos
      · exact Real.continuous_sin
    exact (continuous_const.mul ((h.cont i).comp continuous_fst)).mul
      (hw.comp (continuous_const.mul continuous_snd))
  · rintro rfl t _
    simp [series,block,wave]
  · rintro rfl t _
    simp [series,block,wave,nu_sin]

private theorem block_deriv (p : Bool) (c : ℝ → ℕ → ℝ) (k : ℕ) (t z : ℝ) :
    HasDerivAt (block p c k t) (block (!p) (nextCoeff p c) k t z) z := by
  unfold block
  refine HasDerivAt.fun_sum
    (A := fun i x => 2*c t i * wave p (nu i*x))
    (A' := fun i => 2*nextCoeff p c t i * wave (!p) (nu i*z)) ?_
  intro i _
  have h := (hasDerivAt_id' z).const_mul (nu i)
  cases p
  · apply (h.cos.const_mul (2*c t i)).congr_deriv
    simp only [nextCoeff,wave,Bool.not_false,if_true,Bool.false_eq_true,if_false]
    ring
  · apply (h.sin.const_mul (2*c t i)).congr_deriv
    simp only [nextCoeff,wave,Bool.not_true,if_true,Bool.false_eq_true,if_false]
    ring

theorem Bound.link (h : Bound a T (n+1) c B) (p : Bool) :
    StripLink a T (series p c) (series (!p) (nextCoeff p c)) := by
  intro t ht z _
  have h₀ := Summable.of_norm_bounded (h.summable.mul_left 2)
    (f := fun k => block p c k t 0) (fun k => h.norm p ht k 0)
  exact (hasDerivAt_tsum (g := fun k => block p c k t)
    (g' := fun k => block (!p) (nextCoeff p c) k t) (y₀ := (0:ℝ))
    (h.summable.mul_left 2) (fun k x => block_deriv p c k t x)
    ((h.step p).norm (!p) ht) h₀ z).hasDerivWithinAt

theorem Bound.strip (h : Bound a T n c B) (p : Bool) :
    Strip a T n p p (series p c) := by
  induction n generalizing c p with
  | zero => exact h.zero p
  | succ n ih => exact Strip.of_step (h.zero p) (h.link p) (ih (h.step p) (!p))


end Synthesis
end Neumann
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Neumann.Synthesis.Bound.strip
