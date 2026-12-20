import SolitonClassification.Sheets.Passage

/-! # Lifted limiting endpoint and flow consistency at all moving samples -/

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
namespace Series

def longMap (s : Series) (F : ReturnMap) (m : ℕ → ℕ) (b : ℕ → ℝ) :=
  shifted F (s.lapControls m) (freq m) (fun n => ((0:Body),b n))

variable {s : Series} {m : ℕ → ℕ} {b : ℕ → ℝ} {θ T β : ℝ}
    {F : ReturnMap} {z : Frame}

theorem passage (y : s.Many m T) (u : Tendsto b atTop (𝓝 β))
    (v : Ready θ (Cycles.center T,z) F) :
    s.Passage θ m b z (F (Cycles.center T,z) ⊤-(0,β)) (s.longMap F m b)
      (linearPart F (Cycles.center T,z) ⊤) (secondPart F (Cycles.center T) z) := by
  refine ⟨endpoint_quadratic v.smooth y.ctrl y.freq_limit _,?_,?_⟩
  · intro x a
    exact ((v.smooth.continuousAt.tendsto.comp (y.ctrl.prodMk_nhds a)).eval y.freq_limit).sub
      (tendsto_const_nhds.prodMk_nhds u)
  intro a d f h
  have l : ∀ᶠ n in atTop, Shot θ (s.lapControls m n,s.atFrame a d n) (2*m n:ℕ)
      (s.atFrame a (s.nextWave d m) n) := by
    filter_upwards [f,s.safe] with n j k
    exact whole_solution (s.g n) k j _ _
  filter_upwards [at_endpoint v (y.ctrl.prodMk_nhds h) y.large l] with n o
  change F (s.lapControls m n,s.atFrame a d n) (2*m n:ℕ)-(0,b n)=_
  rw [o,atFrame,atFrame,Pi.add_apply,frame_offset]

theorem passage_exists {σ t : ℝ} (h : Sign σ) (i : 0<t)
    (y : s.Many m T) (u : Tendsto b atTop (𝓝 β)) (θ : ℝ) :
    ∃ G A B, s.Passage θ m b (initialFrame σ t) (spinModel σ t T 1-(0,β)) G A B := by
  obtain ⟨F,v⟩ := prepare h i θ T
  rw [←v.model h i]
  exact ⟨_,_,_,passage y u v⟩

end Series
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Series.passage_exists
