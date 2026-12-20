import SolitonClassification.Mirror.StressPattern

/-! # Uniform convergence of stress over the full parameter line -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Mirror
open Reflection SlowStress

namespace Run
variable {σ a : ℝ} {n : ℕ} {P : ℕ → Journey} (h : Run σ a n P)
include h

theorem states {ε : ℝ} (i : 0<ε) :
    ∀ᶠ j in atTop, ∀ s∈Icc (0:ℝ) 1, ‖(P j).z s-model σ a (elapsedAt n a) s‖<ε := by
  obtain ⟨Z,t,u⟩ := h.paths
  filter_upwards [u,(fiber_limit Z).eventually (Metric.ball_mem_nhds _ i)] with j e l s b
  have v : ‖fiber j Z-fiber ⊤ Z‖<ε := by rwa [←dist_eq_norm]
  rw [e,←t b]
  exact lt_of_le_of_lt ((fiber j Z-fiber ⊤ Z).norm_coe_le_norm (clip s)) v

theorem width_close {ε : ℝ} (i : 0<ε) :
    ∀ᶠ j in atTop, ∀ s : ℝ, |(P j).arc.w s-stripe a (n*s)|<ε := by
  filter_upwards [h.states i] with j e s
  let f (r : ℝ) := (P j).arc.w r-stripe a (n*r)
  have y : Function.Periodic f 2 := by
    intro r
    simp only [f,(P j).w_p r,mul_add,(stripe_repeat h.axis.1).nat_mul n _]
  have v (r : ℝ) (b : r∈Icc (0:ℝ) 1) : f (-r)=f r := by
    simp only [f,Journey.arc,Hits.w_even _ _ _ b,mul_neg,stripe_even h.axis.1]
  obtain ⟨x,c,z⟩ := Hits.range_even y v s
  change |f s|<ε
  rw [z]
  have k := (norm_fst_le ((P j).z x-model σ a (elapsedAt n a) x).2.1).trans
    ((norm_fst_le ((P j).z x-model σ a (elapsedAt n a) x).2).trans
      (norm_snd_le ((P j).z x-model σ a (elapsedAt n a) x)))
  unfold f
  rw [Journey.arc,(Hits.w_match _ _).agrees c,stripe,←mul_assoc,mul_comm (quarterMass a),
    ←Real.norm_eq_abs]
  exact k.trans_lt (e x c)

end Run

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.Run.states
#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.Run.width_close
