import SolitonClassification.Reflection.PointwiseMaps

/-! # Control the difference quotient while the point of evaluation also moves -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Pointwise

variable {X E F : Type} [TopologicalSpace X] [CompactSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem moving_estimate {T : Type} {g : Filter T} {v w : T → E} {A : T → E →L[ℝ] F}
    {f : E → F} {z : E} {D : E →L[ℝ] F} {ε : ℝ} (i : 0<ε)
    (d : HasStrictFDerivAt f D z) (h : Tendsto v g (𝓝 z)) (k : Tendsto w g (𝓝 z))
    (a : Tendsto A g (𝓝 D)) :
    ∀ᶠ p in g, ‖f (v p)-f (w p)-A p (v p-w p)‖≤ε*‖v p-w p‖ := by
  have b := (h.prodMk_nhds k).eventually
    ((Asymptotics.isLittleO_iff.mp d.isLittleO) (show 0<ε/2 by positivity))
  have c := (tendsto_const_nhds (x:=D)).sub a
  rw [sub_self] at c
  filter_upwards [b,(tendsto_zero_iff_norm_tendsto_zero.mp c).eventually_lt_const
    (show 0<ε/2 by positivity)] with p r s
  have l : ‖(D-A p) (v p-w p)‖≤ε/2*‖v p-w p‖ :=
    (D-A p).le_of_opNorm_le_of_le s.le le_rfl
  rw [sub_apply] at l
  have t := (norm_add_le _ _).trans (add_le_add r l)
  rw [sub_add_sub_cancel,←add_mul,add_halves] at t
  exact t

theorem uniform_estimate {f : E → F} {z : C(X,E)} (D : C(X,E →L[ℝ] F))
    (d : ∀ x, HasStrictFDerivAt f (D x) (z x)) {ε : ℝ} (i : 0<ε) :
    ∀ᶠ p : C(X,E) × C(X,E) in 𝓝 (z,z), ∀ x∈(univ : Set X),
      ‖f (p.1 x)-f (p.2 x)-D x (p.1 x-p.2 x)‖≤ε*‖p.1 x-p.2 x‖ := by
  apply isCompact_univ.eventually_forall_of_forall_eventually
  intro x _
  exact moving_estimate i (d x)
    ((continuous_fst.fst.eval continuous_snd).tendsto _)
    ((continuous_fst.snd.eval continuous_snd).tendsto _)
    ((D.continuous.comp continuous_snd).tendsto _)

end Pointwise

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Pointwise.moving_estimate
#print axioms ClosedSimilarity.Limits.Selected.Family.Pointwise.uniform_estimate
