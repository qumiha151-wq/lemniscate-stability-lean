module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! Quantitative control of the two infinite tails.
The index grows towards the saddle on the incoming side. -/
public noncomputable section
open Filter Topology
namespace FiveQuestions.TailTransport

/-- Here a is the ratio of the two transverse factors and b
the term coming from the displacement in the third coordinate. -/
structure Tail (x : ℕ → ℝ) (r D E : ℝ) : Prop where
  nonneg : 0 ≤ r
  short : r < 1
  coeff : 0 ≤ D
  rem : 0 ≤ E
  step : ∀ n, ∃ a b : ℝ, x (n+1) = a*x n+b ∧
    |a-1| ≤ D*r^n ∧ |b| ≤ E*r^n

variable {x : ℕ → ℝ} {r D E M B : ℝ}

/-- Estimate for one edge at an arbitrary height. -/
theorem step_bound (h : Tail x r D E) (n : ℕ) (hx : |x n| ≤ M) :
    |x (n+1)-x n| ≤ (D*M+E)*r^n := by
  obtain ⟨a,b,he,ha,hb⟩ := h.step n
  rw [he,show a*x n+b-x n = (a-1)*x n+b by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  have ht := mul_le_mul ha hx (abs_nonneg _) (ha.trans' (abs_nonneg _))
  calc
    _ ≤ D*r^n*M + E*r^n := add_le_add ht hb
    _ = _ := by ring

/-- A reserve B * r^n absorbs every step and bounds all partial tails. -/
theorem tail_bound (h : Tail x r D E) (hb : 0 ≤ B)
    (hi : |x 0|+B ≤ M) (hfit : D*M+E ≤ B*(1-r)) (n : ℕ) :
    |x n| + B*r^n ≤ M := by
  induction n with
  | zero => simpa using hi
  | succ n ih =>
    have hn := pow_nonneg h.nonneg n
    have hi' : |x n| ≤ M := by linarith only [ih, mul_nonneg hb hn]
    have hs := (step_bound h n hi').trans (mul_le_mul_of_nonneg_right hfit hn)
    have ht := abs_add_le (x (n+1)-x n) (x n)
    rw [sub_add_cancel] at ht
    rw [pow_succ]
    linarith only [ih, hs, ht]

/-- Infinite transport and a posteriori error, including every
intermediate index. No limiting covector is assumed in the inputs. -/
theorem tail_limit (h : Tail x r D E) (hb : 0 ≤ B)
    (hi : |x 0|+B ≤ M) (hfit : D*M+E ≤ B*(1-r)) :
    ∃ A : ℝ, Tendsto x atTop (𝓝 A) ∧ ∀ n, |x n-A| ≤ B*r^n := by
  have inc : ∀ n, dist (x n) (x (n+1)) ≤ (D*M+E)*r^n := by
    intro n
    rw [dist_comm,Real.dist_eq]
    apply step_bound h n
    exact le_trans (le_add_of_nonneg_right (mul_nonneg hb (pow_nonneg h.nonneg n)))
      (tail_bound h hb hi hfit n)
  obtain ⟨A,ha⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (f:=x) r (D*M+E) h.short inc)
  refine ⟨A,ha,fun n => ?_⟩
  rw [← Real.dist_eq]
  refine (dist_le_of_le_geometric_of_tendsto (f:=x) r (D*M+E) h.short inc ha n).trans ?_
  rw [div_le_iff₀ (sub_pos.mpr h.short)]
  linarith only [mul_le_mul_of_nonneg_right hfit (pow_nonneg h.nonneg n)]

/-- Distinct central derivatives remain distinct at the two ends. -/
theorem two_limits {y : ℕ → ℝ} (h : Tail x r D E) (g : Tail y r D E)
    (hb : 0 ≤ B) (hx : |x 0|+B ≤ M) (hy : |y 0|+B ≤ M)
    (hfit : D*M+E ≤ B*(1-r)) (hgap : 2*B < |x 0-y 0|) :
    ∃ A C : ℝ, Tendsto x atTop (𝓝 A) ∧ Tendsto y atTop (𝓝 C) ∧ A ≠ C := by
  obtain ⟨A,hA,eA⟩ := tail_limit h hb hx hfit
  obtain ⟨C,hC,eC⟩ := tail_limit g hb hy hfit
  refine ⟨A,C,hA,hC,?_⟩
  rintro rfl
  have h₁ := eA 0
  have h₂ := eC 0
  simp only [pow_zero,mul_one] at h₁ h₂
  have ht := abs_sub_le (x 0) A (y 0)
  rw [abs_sub_comm A] at ht
  linarith only [ht,h₁,h₂,hgap]

/-- Uniform contraction of the mixed boundary equations rules out
any nonzero bounded variation, even for a nonperiodic sequence.
The index may include both the time and a coordinate. -/
theorem no_bounded_variation {ι : Type*} [Nonempty ι] (v : ι → ℝ)
    {q : ℝ} (hq : q < 1) (h0 : ∀ i, 0 ≤ v i)
    (hfin : BddAbove (Set.range v))
    (hstep : ∀ R : ℝ, (∀ i, v i ≤ R) → ∀ i, v i ≤ q*R) :
    ∀ i, v i = 0 := by
  let S := sSup (Set.range v)
  have hle : ∀ i, v i ≤ S := fun i => le_csSup hfin (Set.mem_range_self i)
  have hsq : S ≤ q*S := by
    apply csSup_le (Set.range_nonempty v)
    rintro _ ⟨i,rfl⟩
    exact hstep S hle i
  intro i
  have hn : S ≤ 0 := by
    by_contra! hh
    exact (not_lt_of_ge hsq) (by simpa using mul_lt_mul_of_pos_right hq hh)
  exact le_antisymm ((hle i).trans hn) (h0 i)

#print axioms step_bound
#print axioms tail_bound
#print axioms tail_limit
#print axioms two_limits
#print axioms no_bounded_variation
end FiveQuestions.TailTransport
