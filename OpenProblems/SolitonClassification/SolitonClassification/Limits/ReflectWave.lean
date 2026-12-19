import SolitonClassification.Limits.PhaseTrajectory

/-! # Parity of the quartic oscillator around its positive crest -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Phased

theorem wave_reverse (r x : ℝ) :
    M (phase r (-x))=M (phase r x) ∧ V (phase r (-x))= -V (phase r x) := by
  let p (t : ℝ) := (M (phase r t),V (phase r t))
  let q (t : ℝ) := (M (phase r (-t)),-V (phase r (-t)))
  have a : 0∈Ioo (-|x|-1) (|x|+1) := ⟨by linarith [abs_nonneg x],by linarith [abs_nonneg x]⟩
  have b : x∈Icc (-|x|-1) (|x|+1) :=
    ⟨by linarith [neg_abs_le x],by linarith [le_abs_self x]⟩
  have d (t : ℝ) : HasDerivAt (phase r) r t := by
    unfold phase
    simpa only [mul_one] using (((hasDerivAt_id' t).const_mul r).add_const crest)
  have e (t : ℝ) : HasDerivAt (fun s => phase r (-s)) (-r) t := by
    simpa only [mul_neg,mul_one,Function.comp_def] using ((d (-t)).comp t (hasDerivAt_id' t).neg)
  have i : p x=q x := by
    refine clock_unique (r:=fun _ => r) (p:=p) (q:=q) a continuousOn_const
      (fun t _ => ((M_d _).comp t (d t)).prodMk ((V_d _).comp t (d t))) (fun t _ => ?_) ?_ b
    · apply (((M_d _).comp t (e t)).prodMk ((V_d _).comp t (e t)).neg).congr_deriv
      simp only [Limits.field,q]
      ext <;> ring
    simp [p,q,phase,crest_data]
  obtain ⟨j,k⟩ := Prod.mk.inj i
  exact ⟨j.symm,by rw [k,neg_neg]⟩

end Phased

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Phased.wave_reverse
