import SolitonClassification.Limits.SimpleEllipse
import SolitonClassification.Limits.StressIntegrals

/-! # A positive limiting stress gives a uniform lower bound against long returns -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Convergence
variable {p : ℕ → Profile} {Y W : ℝ → ℂ} {x : ℝ}
  (a : Convergence (fun n => (p n).slow) Y W)
include a

theorem floor_on {I : Set ℝ} (k : IsCompact I) (e : ∀ x∈I, 0<‖W x‖) :
    ∃ δ : ℝ, 0<δ ∧ ∀ᶠ n in atTop, ∀ x∈I, δ≤(p n).slow.w x := by
  rcases I.eq_empty_or_nonempty with rfl|i
  · exact ⟨1,zero_lt_one,Eventually.of_forall fun _ _ j => (notMem_empty _ j).elim⟩
  obtain ⟨x,u,h⟩ := k.exists_isMinOn i (Profile.trace a).wc.norm.continuousOn
  have j := e x u
  refine ⟨‖W x‖/2,by positivity,?_⟩
  by_contra o
  have w := not_eventually.mp o
  simp only [not_forall,not_le] at w
  obtain ⟨φ,b,r⟩ := extraction_of_frequently_atTop w
  choose t m v using r
  obtain ⟨y,c,ψ,g,z⟩ := k.tendsto_subseq m
  have d := (a.norm y).comp ((b.tendsto_atTop.comp g.tendsto_atTop).prodMk z)
  have q : ‖W y‖ ≤ ‖W x‖/2 := le_of_tendsto d
    (Eventually.of_forall fun n => (v (ψ n)).le)
  have r' : ‖W x‖≤‖W y‖ := h c
  linarith

theorem elliptic_floor {L : ℝ} (l : Tendsto (fun n => (p n).length) atTop (𝓝 L))
    (e : Ellipse Y W) :
    ∃ δ : ℝ, 0<δ ∧ ∀ᶠ n in atTop, ∀ x, δ≤(p n).slow.w x := by
  obtain ⟨δ,d,v⟩ := a.floor_on (isCompact_Icc (a:=0) (b:=L+1))
    (fun x _ => (e.2.2.2.2.2.2 x).1)
  refine ⟨δ,d,?_⟩
  filter_upwards [v,l.eventually_lt_const (by linarith : L<L+1)] with n i j
  intro x
  have w : Function.Periodic (p n).slow.w (p n).length := (p n).stress_closed.comp (fun z => ‖z‖)
  obtain ⟨y,h,k⟩ := w.exists_mem_Ico (p n).length_pos x 0
  rw [k]
  exact i y ⟨h.1,by linarith [h.2]⟩

end Convergence

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Convergence.floor_on
#print axioms ClosedSimilarity.Limits.Convergence.elliptic_floor
