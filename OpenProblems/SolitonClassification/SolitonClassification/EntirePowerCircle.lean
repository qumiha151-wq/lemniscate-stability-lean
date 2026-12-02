import SolitonClassification.EntireIntegralCircle

noncomputable section
open Complex Filter Set
open scoped Topology BigOperators
namespace ClosedSimilarity.MeromorphicCurvature

/-- Any positive power of curvature with an entire extension on an accumulating
set gives an integral relation, including at zeros of that power. -/
theorem entireIntegralTrace_of_power {k : ℝ→ℝ} {m : ℕ} (hm : 0<m) (f : ℂ→ℂ)
    (af : ∀z,AnalyticAt ℂ f z) (agree : ∃r : ℝ,∃ᶠ (s : ℝ) in 𝓝[≠] r,f (s:ℂ)=(k s:ℂ)^m) :
    EntireIntegralTrace k := by
  classical
  let j : Fin m:=⟨0,hm⟩
  let A:=fun (i : Fin m) (z : ℂ)=>if i=j then -f z else 0
  refine ⟨m,A,hm,?_,?_⟩
  · intro i z
    by_cases h : i=j
    · simpa [A,h,Pi.neg_def] using (af z).neg
    · simpa only [A,if_neg h] using (analyticAt_const (v:=(0:ℂ)) (x:=z) (𝕜:=ℂ))
  · obtain ⟨r,hr⟩:=agree
    refine ⟨r,hr.mono (fun s hs=>?_)⟩
    have total : (∑i,A i (s:ℂ)*(k s:ℂ)^(i:ℕ))= -f (s:ℂ) := by
      rw [Finset.sum_eq_single j]
      · simp [A,j]
      · intro i _ ne
        simp [A,ne]
      · simp
    rw [total,hs]
    exact add_neg_cancel _

end ClosedSimilarity.MeromorphicCurvature
namespace ClosedSimilarity.ClosedUnitFrenetCurve

theorem power_trace_circle (c : ClosedUnitFrenetCurve) (a b vx vy : ℝ)
    (law : ∀s,c.positionForce s= -a*c.normalSupport s-b*c.tangentSupport s+
      vx*c.ty s-vy*c.tx s) {m : ℕ} (hm : 0<m) (f : ℂ→ℂ) (af : ∀z,AnalyticAt ℂ f z)
    (agree : ∃r : ℝ,∃ᶠ (s : ℝ) in 𝓝[≠] r,f (s:ℂ)=(c.k s:ℂ)^m) :
    ∃(K : ℝ) (O Z : ℂ), K≠0 ∧ Z≠0 ∧ (∀s,c.k s=K) ∧
      ∀s:ℝ,(c.x s:ℂ)+(c.y s:ℂ)*I=O+Z*exp (((K*s:ℝ):ℂ)*I) :=
  c.entire_integral_curvature_circle a b vx vy law
    (MeromorphicCurvature.entireIntegralTrace_of_power hm f af agree)

end ClosedSimilarity.ClosedUnitFrenetCurve
#print axioms ClosedSimilarity.ClosedUnitFrenetCurve.power_trace_circle

