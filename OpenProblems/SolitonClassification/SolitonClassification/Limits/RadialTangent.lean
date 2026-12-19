import SolitonClassification.Limits.DirectionChoice

/-! # The full sequence of tangents converges to the radial velocity -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 79000

namespace ClosedSimilarity.Limits

namespace Convergence
variable {p : ℕ → Profile} {Y W : ℝ → ℂ} {x : ℝ}
  (a : Convergence (fun n => (p n).slow) Y W)
include a

/-- The direction of motion is determined locally even without a choice
of orientation in advance. The conclusion also allows moving base points. -/
theorem tangent_limit (h : ∀ᶠ y in 𝓝 x, W y=0) (g : 0<‖Y x‖) :
    Tendsto (fun q => (p q.1).slow.T q.2) (focus x) (𝓝 (deriv Y x)) := by
  rw [Metric.tendsto_nhds]
  intro ε e
  by_contra k
  rw [not_eventually] at k
  unfold focus at k
  obtain ⟨q,hq,w⟩ := frequently_iff_seq_forall.mp k
  obtain ⟨v,hv,u,hu,tu⟩ := (isCompact_sphere (0:ℂ) 1).tendsto_subseq
    (x:=fun n => (p (q n).1).slow.T x) (by intro n;rw [Metric.mem_sphere,dist_zero_right,Motion.unit])
  rw [Metric.mem_sphere,dist_zero_right] at hv
  let r := fun n => (q (u n)).1
  have j : Tendsto r atTop atTop := tendsto_fst.comp (hq.comp hu.tendsto_atTop)
  have eq := tendsto_nhds_unique (tu.pow 2)
    (((a.tangent_line h g).comp (at_focus x)).comp j)
  have b : Tendsto (fun y => (p (r y.1)).slow.T y.2) (focus x) (𝓝 v) := by
    apply lift_direction (f:=fun n => (p (r n)).slow.T)
      (fun n => (p (r n)).slow.T_c) hv tu
    rw [eq]
    have ar : Convergence (fun n => (p (r n)).slow) Y W := a.reindex j
    exact ar.tangent_line h g
  have d : HasDerivAt Y v x := derivative_limit (f:=fun n => (p (r n)).slow.Y)
    (fun t => (a.point t).comp j) (Eventually.of_forall fun y => (p (r y.1)).slow.dY y.2) b
  have u0 : Tendsto (fun n => (n,(q (u n)).2)) atTop (focus x) :=
    tendsto_id.prodMk (tendsto_snd.comp (hq.comp hu.tendsto_atTop))
  rw [←d.deriv] at b
  obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.mp (b.comp u0) ε e).exists
  exact w (u n) hn

theorem radial_derivative (h : ∀ᶠ y in 𝓝 x, W y=0) (g : 0<‖Y x‖) :
    HasDerivAt Y (deriv Y x) x ∧ ‖deriv Y x‖=1 ∧
      (deriv Y x=axis Y x ∨ deriv Y x= -axis Y x) := by
  let : (focus x).NeBot := by unfold focus;infer_instance
  have u := a.tangent_limit h g
  refine ⟨derivative_limit (f:=fun n => (p n).slow.Y)
    (u:=fun q => (p q.1).slow.T q.2) a.point (Eventually.of_forall fun q => (p q.1).slow.dY q.2) u,
    tendsto_nhds_unique u.norm (tendsto_const_nhds.congr fun q => ((p q.1).slow.unit q.2).symm),
    sq_eq_sq_iff_eq_or_eq_neg.mp (tendsto_nhds_unique (u.pow 2) (a.tangent_line h g))⟩

end Convergence

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Convergence.tangent_limit
#print axioms ClosedSimilarity.Limits.Convergence.radial_derivative
