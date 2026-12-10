import LengthGrowth.ActualFlow.RadialPhaseInverse

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace LengthGrowth.RadialWiener

/-- Continuity of increasing slice inverses, including a one-sided time
boundary with no time derivative. Only the original phase at fixed labels
must be continuous there. -/
theorem inverse_continuous_on_time {J:Set ℝ} {θ g:ℝ→ℝ→ℝ}
    (co:∀u,ContinuousOn (fun t=>θ t u) J)
    (inc:∀t∈J,StrictMono (θ t)) (right:∀t∈J,∀y,θ t (g t y)=y) :
    ContinuousOn (Function.uncurry g) (J ×ˢ (univ:Set ℝ)) := by
  let Ω:=J ×ˢ (univ:Set ℝ)
  intro z hz
  have ct (u) : ContinuousWithinAt (fun w:ℝ×ℝ=>θ w.1 u) Ω z :=
    ((co u).comp continuousOn_fst (fun _ h=>h.1)) z hz
  have cy : ContinuousWithinAt (fun w:ℝ×ℝ=>w.2) Ω z := continuous_snd.continuousWithinAt
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have lt : θ z.1 a<z.2 := (inc _ hz.1 ha).trans_eq (right _ hz.1 _)
    filter_upwards [(ct a).tendsto.eventually_lt cy.tendsto lt,self_mem_nhdsWithin] with w h hw
    exact (inc _ hw.1).lt_iff_lt.mp (h.trans_eq (right _ hw.1 _).symm)
  · intro b hb
    have lt : z.2<θ z.1 b := (right _ hz.1 _).symm.trans_lt (inc _ hz.1 hb)
    filter_upwards [cy.tendsto.eventually_lt (ct b).tendsto lt,self_mem_nhdsWithin] with w h hw
    exact (inc _ hw.1).lt_iff_lt.mp ((right _ hw.1 _).trans_lt h)

end LengthGrowth.RadialWiener
#print axioms LengthGrowth.RadialWiener.inverse_continuous_on_time
