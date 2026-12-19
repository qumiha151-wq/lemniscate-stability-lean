import SolitonClassification.Limits.CirclePeriod

/-! # No unquantized elliptic support limits outside the two-zero exception -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 72000

namespace ClosedSimilarity.Limits

namespace Convergence
variable {p : ℕ → Profile} {Y W : ℝ → ℂ} {x : ℝ}
  (a : Convergence (fun n => (p n).slow) Y W)
include a

theorem extract {φ : ℕ → ℕ} (h : StrictMono φ) :
    Convergence (fun n => (p (φ n)).slow) Y W := by
  have i (x : ℝ) : Tendsto (fun v : ℕ × ℝ => (φ v.1,v.2)) (focus x) (focus x) :=
    (h.tendsto_atTop.comp tendsto_fst).prodMk tendsto_snd
  constructor
  · simpa only [Function.comp_def] using a.fast.comp h.tendsto_atTop
  · simpa only [Function.comp_def] using a.gen.comp h.tendsto_atTop
  · intro x
    simpa only [Function.comp_def] using (a.pos x).comp (i x)
  intro x
  simpa only [Function.comp_def] using (a.stress x).comp (i x)

theorem support_revolutions {u : ℕ → ℝ} {L : ℝ} (e : Ellipse Y W)
    (l : Tendsto u atTop (𝓝 L)) (b : ∀ n, (p n).SupportLap (u n))
    (j : ∀ n, ¬(p n).TwoRoots) :
    ∃ k : ℕ, 1≤k ∧ angleFrom W 0 L=k*π := by
  rcases a.support_class e l b with c|d
  · have v := a.minimum_support_limit e l b
    rw [c,one_pow] at v
    obtain ⟨R,r⟩ := high_chart (by norm_num : (0:ℝ)<1/2)
    obtain ⟨φ,i,y⟩ := extraction_of_frequently_atTop
      (((a.high.eventually (eventually_ge_atTop R)).and
        (v.eventually_const_lt (by norm_num : (1:ℝ)/2<1))).frequently)
    let g (n : ℕ) := Classical.choice (r _ (y n).1 (y n).2.le)
    obtain ⟨_,k,m,t⟩ := (a.extract i).circle_period e c (l.comp i.tendsto_atTop)
      (fun n => b (φ n)) g (fun n => j (φ n))
    refine ⟨k,m,?_⟩
    have d (x : ℝ) : angular W x=omega0 := by
      rw [angular,radius,e.circle_weight c,Real.sqrt_one,div_one]
    simp only [angleFrom,d,intervalIntegral.integral_const,smul_eq_mul,sub_zero]
    rw [mul_comm,t]
  exact d

end Convergence

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Convergence.support_revolutions
