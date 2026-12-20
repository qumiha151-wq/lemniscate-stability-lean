import LengthGrowth.Inflections.NaturalScale

/-! # Weak convergence for all continuous tests at the natural physical scale -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Inflections
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront

open LengthGrowth.RotatingFront.Rows
open LengthGrowth.RotatingFront.Rows.Join
open LengthGrowth.Winding


variable {r L : ℝ → ℝ} {Z : ℝ → ℝ → ℂ} {V : ℝ → ℝ → ℝ}

theorem all_tests (p : ∀ t, 0 ≤ t → 0 < r t)
    (u : Tendsto (fun t => dilation t/r t) atTop (𝓝 1))
    (v : ∀ t, 0 ≤ t → Continuous (V t) ∧ ∀ x, 0 < V t x)
    (z : ∀ t, 0 ≤ t → Continuous (Z t))
    {A : ℝ} (a : 1 ≤ A) (disk : ∀ t, 0 ≤ t → ∀ x, ‖Z t x/(dilation t:ℂ)‖ ≤ A)
    (h : ∀ g, Winding.Test g → Tendsto (fun t => mean (r t) (Z t) (V t) g)
      atTop (𝓝 (uniform g))) (f : ℂ → ℝ) (c : Continuous f) :
    Tendsto (fun t => mean (dilation t) (Z t) (V t) f) atTop (𝓝 (uniform f)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have e : 0 < ε/4 := by positivity
  have b := isCompact_closedBall (0:ℂ) A
  obtain ⟨D,g,d,j,m⟩ := compact_tests b ⟨0,Metric.mem_closedBall_self (zero_le_one.trans a)⟩
    c.continuousOn e
  have k : |uniform f - D*uniform g| ≤ ε/4 := by
    apply circle_comparison c j.cont
    intro x
    have i : circle x ∈ Metric.closedBall (0:ℂ) A := by simpa [circle_norm] using a
    simpa using m _ i (circle x)
  have q : Tendsto (fun t => D*(A*|dilation t/r t-1|)) atTop (𝓝 0) := by
    simpa using (((u.sub_const 1).abs).const_mul A).const_mul D
  filter_upwards [eventually_ge_atTop (0:ℝ),q.eventually (gt_mem_nhds e),
    Metric.tendsto_nhds.mp ((h g j).const_mul D) _ e] with t ht δ y
  have w := mean_comparison ht (p t ht) (v t ht).1 (v t ht).2 (z t ht) c j d (disk t ht) m
  rw [Real.dist_eq] at y ⊢
  rw [abs_lt]
  constructor <;> linarith only [abs_le.mp w,abs_le.mp k,abs_lt.mp y,δ]

end LengthGrowth.Inflections

#print axioms LengthGrowth.Inflections.all_tests
