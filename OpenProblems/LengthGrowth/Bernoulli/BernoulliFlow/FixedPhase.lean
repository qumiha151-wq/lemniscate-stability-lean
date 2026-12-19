import BernoulliFlow.FixedLimits

/-! # A single reference curvature for the whole asymptotic trajectory -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000

namespace BernoulliFlow


namespace Evolution

open LengthGrowth LengthGrowth.ActualFlow LengthGrowth.ActualFlow.ForwardImmersion
open ClosedSimilarity ClosedSimilarity.Turning OneTurnFlow
open Contraction Entry

open Smoothing (slice slice_eq Family)
variable {c : ForwardImmersion} {s t : ℝ}

theorem shift_subsequence (u : ℝ → ℝ) :
    ∃ (b : ℝ) (r : ℕ → ℝ), Tendsto r atTop atTop ∧
    ∀ x, Tendsto (fun n => K (x+u (r n))) atTop (𝓝 (K (x+b))) := by
  have p : Function.Periodic (fun a x => K (x+a)) tau := by
    intro a;funext x;dsimp only;rw [←add_assoc,K_p]
  choose z hz e using fun n : ℕ => p.exists_mem_Ico tp (u n) 0
  simp only [zero_add] at hz
  obtain ⟨b,_,r,hr,l⟩ := isCompact_Icc.tendsto_subseq (x:=z)
    (fun n => Ico_subset_Icc_self (hz n))
  refine ⟨b,fun n => (r n:ℝ),tendsto_natCast_atTop_atTop.comp hr.tendsto_atTop,fun x => ?_⟩
  have i := (K_c.tendsto (x+b)).comp (l.const_add x)
  apply i.congr'
  exact Eventually.of_forall (fun n => (congrFun (e (r n)) x).symm)

/-- Only the identification of the limit uses a subsequence. Its existence for the
full time axis comes from the velocity bound. -/
theorem Inside.fixed_phase (a : Inside c s) :
    ∃ b, TendstoUniformly (bend c) (fun x => K (x+b)) atTop := by
  obtain ⟨k,h⟩ := a.bend_limit
  obtain ⟨b,r,v,l⟩ := shift_subsequence (fun u => offset c u-phase c u)
  have e (x : ℝ) : k x=K (x+b) := by
    have p := (a.compare_κ.err.at_label a (fun u => x+offset c u)).comp v
    have i := p.add (l x)
    rw [zero_add] at i
    refine tendsto_nhds_unique ((h.tendsto_at x).comp v) (i.congr' ?_)
    filter_upwards with n
    simp only [Function.comp_apply,bend,ref,←add_sub_assoc,sub_add_cancel]
  exact ⟨b,by rwa [←funext e]⟩
end Evolution

end BernoulliFlow

#print axioms BernoulliFlow.Evolution.Inside.fixed_phase
