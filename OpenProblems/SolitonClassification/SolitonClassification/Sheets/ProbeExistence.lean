import SolitonClassification.Sheets.SmoothProbe

/-! # Recover local solution families at the prescribed stress scales -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Sheets
open Cycles Cycles.Discrete Reflection SlowStress Mirror
theorem probe_exists {θ : ℝ} {z : Frame} (i : 0<z.1.2) {J : Window}
    (v : Prepared θ span z J) {c : ℕ → ℝ} (l : Tendsto c atTop atTop) :
    ∃ x, ProbeSeries θ z J c x := by
  obtain ⟨S,d,k,h⟩ := probe_smooth θ i
  let U n := slice (S (c n)⁻¹) ⊤
  let x (n : ℕ) (s : ℝ) := z+(c n)⁻¹ • U n s
  have a := l.inv_tendsto_atTop
  refine ⟨x,l,?_,?_⟩
  · have q : Tendsto (fun n => (((c n)⁻¹,0):Coeff)) atTop (𝓝 (0,0)) :=
      a.prodMk_nhds tendsto_const_nhds
    filter_upwards [a.eventually h,LocalStep.eventually v l q
      (tendsto_const_nhds (x:=z))] with n r t
    refine ⟨ScaledPath.unscale r,?_⟩
    exact congrArg (fun v => z+(c n)⁻¹ • v) (TestPath.end_value r t)
  intro s b
  have f : Tendsto (@Prod.fst ℕ ℝ) (focus s) atTop := tendsto_fst
  have g : Tendsto (@Prod.snd ℕ ℝ) (focus s) (𝓝 s) := tendsto_snd
  have e := (d.tendsto.comp (a.comp f)).eval
    ((tendsto_const_nhds (x:=(⊤:Index))).prodMk_nhds ((clip_c.tendsto s).comp g))
  rw [←k b]
  apply e.congr'
  filter_upwards [(l.comp f).eventually (eventually_gt_atTop 0)] with p j
  dsimp only [x]
  rw [add_sub_cancel_left,smul_inv_smul₀ (show c p.1≠0 from ne_of_gt j)]
  rfl
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.probe_exists
