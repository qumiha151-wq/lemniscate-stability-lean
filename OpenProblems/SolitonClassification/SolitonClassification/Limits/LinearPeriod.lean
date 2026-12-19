import SolitonClassification.Limits.FixedInputs

/-! # Any limit of genuine multi-cycle periods carries a nonconstant periodic linear solution -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Phased

structure LinearPeriod (z : State) (L : ℝ) (D : ℝ → State) : Prop where
  pos : 0<L
  periodic : Function.Periodic D L
  fixed : ∀ t, params (D t)=0
  varies : ∃ x∈Icc 0 L, ∃ y∈Icc 0 L, 1≤‖D x-D y‖
  law : ∀ t, HasDerivAt D (fderiv ℝ mean z (D t)) t

theorem multiple_limit {r : ℕ → ℝ} {f : ℕ → ℝ → State} {k : ℕ → ℕ} {L : ℝ} {z : State}
    (h : Tendsto r atTop atTop) (p : 0<W z) (v : Near f z)
    (a : ∀ n, Multiple (r n) (f n) (k n))
    (l : Tendsto (fun n => span (r n) (k n)) atTop (𝓝 L)) :
    ∃ D, LinearPeriod z L D := by
  choose c b w using fun n => (a n).normalized
  let g n := advance (r n) (f n)
  have u : Pair r c g f z :=
    ⟨h,p,fun n => (a n).next,fun n => (a n).toTrajectory,v.shift (fun n => tick (r n)),v,b⟩
  obtain ⟨φ,i,D,t,m⟩ := u.limit_equation
  obtain ⟨j,q⟩ := separation_limit (l.comp i.tendsto_atTop) t (fun n => w (φ n))
  have r₀ (s : ℝ) : Tendsto (fun n => gap c g f (φ n) s) atTop (𝓝 (D s)) :=
    (t s).comp (tendsto_id.prodMk tendsto_const_nhds)
  refine ⟨D,j,fun s => ?_,fun s => ?_,q,m⟩
  · have l' := (t (s+L)).comp (tendsto_id.prodMk ((l.comp i.tendsto_atTop).const_add s))
    refine tendsto_nhds_unique l' ((r₀ s).congr fun n => ?_)
    exact (((a (φ n)).next_period.sub (a _).repeats).smul (c (φ n)) s).symm
  have e : Continuous params := by unfold params;fun_prop
  exact tendsto_nhds_unique ((e.tendsto _).comp (r₀ s))
    (tendsto_const_nhds.congr fun n => ((a (φ n)).toTrajectory.fixed_gap s (c (φ n))).symm)

end Phased

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Phased.multiple_limit
