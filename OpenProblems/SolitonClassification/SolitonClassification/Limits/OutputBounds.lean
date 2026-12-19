import SolitonClassification.Limits.ScaledOutputs

/-! # A uniform bound for length, signed turn, minimum stress and crest scale -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Branch
open Phased

namespace Family
variable {q : ℝ} (f : Family q)

def StableAt (e K : ℝ) : Prop :=
  ∀ x y : ℝ, ‖f.outputs (e,u (f.wave e) x,u (f.wave e) y)-f.outputs (0,1,1)‖≤K*|e|

theorem bounded :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ e in 𝓝 0, f.StableAt e K := by
  have j : DifferentiableAt ℝ (fun e => (f.wave e).2.2.1) 0 :=
    f.analytic_wave.differentiableAt.snd.snd.fst
  exact uniform_composition j (by rw [f.at_zero];rfl) f.outputs_diff

theorem errors {p : Profile} {g : p.slow.Chart} {e K v : ℝ}
    (w : f.StableAt e K) (b : f.Domain e) (h : Fitted g b.1.toArc) (m : p.Runs g v 1) :
    |p.H*v-√2*cycle|≤K*e ∧ |p.H*p.totalTurn v-√2*cycle*(-q/3)|≤K*e ∧
    |p.minimumStress-1|≤K*e ∧ |relativeScale g-1|≤K*e := by
  obtain ⟨x,j⟩ := h.peak_parameter
  obtain ⟨y,i⟩ := h.low_parameter
  change relativeScale g=u (f.wave e) x at j
  change p.minimumStress=(relativeScale g/u (f.wave e) y)^2 at i
  have r := w x y
  rw [←j,f.outputs_zero,outputs,←i,abs_of_pos b.1.small] at r
  rw [(h.readings m).1,(h.readings m).2]
  simpa only [Prod.mk_sub_mk,Prod.norm_def,Real.norm_eq_abs,max_le_iff] using! r

end Family

end Branch

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Branch.Family.errors
