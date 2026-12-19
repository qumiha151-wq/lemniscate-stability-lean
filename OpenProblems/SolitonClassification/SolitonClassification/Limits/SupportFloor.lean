import SolitonClassification.Limits.PredictedFloor

/-! # One half ellipse is a uniform lower bound, including degenerate stress and unbounded periods -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

/-- No lower stress floor, upper bound on the rotation or bound on the
number of traversals is imposed. Only the two-inflection support case is excluded. -/
theorem support_floor {ε : ℝ} (i : 0<ε) :
    ∃ R, ∀ p : Profile, R≤p.H → ¬p.TwoRoots →
      ∀ u, p.SupportLap u → p.HalfBound u ε := by
  apply by_large_sequence
  intro p h f
  push Not at f
  choose u b j using fun n => (f n).2
  obtain ⟨φ,o,Y,W,a⟩ := Profile.compact h
  obtain ⟨r,_,ψ,v,g⟩ := isCompact_Icc.tendsto_subseq
    (x:=fun n => (p (φ n)).observedRatio) (fun n => (p _).observed_range)
  have d := (a.extract v).support_bounds (u:=u ∘ φ ∘ ψ) i g
    (fun n => b (φ (ψ n))) (fun n => (f (φ (ψ n))).1)
  obtain ⟨n,k⟩ := d.exists
  exact j (φ (ψ n)) k

theorem Profile.ratio_square (p : Profile) : p.observedRatio^2=p.minimumStress := by
  obtain ⟨t,_,j,_⟩ := p.least_stress
  exact Real.sq_sqrt ((p.slow.w_nn t).trans_eq j)

theorem Profile.HalfBound.elementary {p : Profile} {u ε : ℝ} (a : p.HalfBound u ε) :
    (2+p.minimumStress)*halfTime-ε<u ∧
    (∀ x, (1+p.minimumStress)*kappaStar-ε<p.inflections x (x+u)) ∧
    ∀ x, minEnergy-ε<p.arcBending x (x+u)/p.A^3 := by
  have l := half_length_bound p.observed_range
  rw [p.ratio_square] at l
  refine ⟨(sub_le_sub l (le_refl ε)).trans_lt a.length,fun x => ?_,fun x => ?_⟩
  · simpa only [halfCount,p.ratio_square] using a.changes x
  have j := (half_mono le_rfl p.observed_range.1).2.2
  rw [flat_lengths.2.1] at j
  exact (sub_le_sub j (le_refl ε)).trans_lt (a.bending x)

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.support_floor
#print axioms ClosedSimilarity.Limits.Profile.HalfBound.elementary
