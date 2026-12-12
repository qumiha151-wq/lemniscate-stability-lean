import LengthGrowth.ActualFlow.RotatingSlab

noncomputable section
open Set Metric Filter Topology MeasureTheory
namespace LengthGrowth.RotatingFront.Matching
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {F : E → E}

namespace Step

/-- Uniform estimates for a full family of true trajectories on one
time step. The local displacement at time one is the linear prediction
plus the function r. -/
theorem exact_step (d : Step F) (hf : Continuous F) :
    ∃ r : E → E, (∀ u, ‖u‖ ≤ radius → ‖r u‖ ≤ 5/10^22) ∧
      (∀ u a, ‖u‖ ≤ radius → ‖a‖ ≤ radius → ‖r u-r a‖ ≤ 3/10^9*‖u-a‖) ∧
      ∀ u, ‖u‖ ≤ radius → ∃ y : ℝ → E,
        y 0 = d.q 0 + u ∧ y 1 = d.q 1 + d.V 1 u + r u ∧
        ∀ t ∈ I, HasDerivAt y (F (y t)) t ∧ ‖y t-d.q t‖ ≤ 3/10^12 := by
  classical
  have all (u : E) : ∃ v : Path E, ‖u‖ ≤ radius → ‖v‖ ≤ small ∧ d.improve hf u v = v := by
    by_cases h : ‖u‖ ≤ radius
    · obtain ⟨v,hv⟩ := d.fixed hf h
      exact ⟨v,fun _ => hv⟩
    · exact ⟨0,fun hu => (h hu).elim⟩
  choose v hv using all
  refine ⟨fun u => weight 1 • ext (v u) 1,?_,?_,?_⟩
  · intro u hu
    rw [norm_smul,Real.norm_of_nonneg (weight_pos _).le]
    have h := (ext_norm (v u) 1).trans (hv u hu).1
    norm_num [weight,small] at h ⊢
    linarith only [h]
  · intro u a hu ha
    have h := d.improve_difference hf hu ha (hv u hu).1 (hv a ha).1
    rw [(hv u hu).2,(hv a ha).2] at h
    rw [←smul_sub,norm_smul,Real.norm_of_nonneg (weight_pos _).le]
    have e := ext_sub (v u) (v a) 1
    norm_num [weight]
    linarith only [e,h]
  intro u hu
  let y (t : ℝ) := d.q t + d.V t u + ∫ x in (0:ℝ)..t, d.source u (v u) x
  have rep (t : ℝ) (ht : t ∈ I) : y t = d.q t + d.increment u (v u) t := by
    have e := normInt_recover _ (d.source_cont hf u (v u)) ht
    change weight t • ext (d.improve hf u (v u)) t = _ at e
    rw [(hv u hu).2] at e
    unfold y increment
    rw [←e,add_assoc]
  refine ⟨y,by simp [y,d.start],?_,?_⟩
  · rw [rep 1 ⟨zero_le_one,le_rfl⟩,increment,add_assoc]
  intro t ht
  refine ⟨?_,by rw [rep t ht,add_sub_cancel_left]; exact d.increment_le ht hu (hv u hu).1⟩
  have hc := d.source_cont hf u (v u)
  have hd := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  apply (((d.dq t).add (d.dV u t)).add hd).congr_deriv
  rw [rep t ht]
  unfold source
  abel

end Step
end LengthGrowth.RotatingFront.Matching
#print axioms LengthGrowth.RotatingFront.Matching.Step.exact_step
