import SolitonClassification.Limits.EllipseOrientation
import SolitonClassification.Limits.UniformFloor

/-! # The reference direction works on the entire moving arc -/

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

theorem avoid_antipode {L : ℝ} {u : ℕ → ℝ} (e : Ellipse Y W)
    (l : Tendsto u atTop (𝓝 L)) {σ : ℝ}
    (b : ∀ t, axis W t ≠ -(spin (σ*angleFrom W 0 t)*axis W 0)) :
    ∀ᶠ n in atTop, ∀ t∈Icc (0:ℝ) 1,
      (p n).slow.e (u n*t)≠ -(spin (σ*angleFrom W 0 (L*t))*(p n).slow.e 0) := by
  have w := e.angular_c (Profile.trace a).wc
  have c : Continuous (angleFrom W 0) :=
    continuous_iff_continuousAt.mpr fun x => (cumulative_d w x).continuousAt
  by_contra h
  have m := not_eventually.mp h
  simp only [not_forall,not_not] at m
  obtain ⟨φ,i,v⟩ := extraction_of_frequently_atTop m
  choose x j k using v
  obtain ⟨y,_,ψ,r,t⟩ := isCompact_Icc.tendsto_subseq j
  have H := i.tendsto_atTop.comp r.tendsto_atTop
  have f := a.direction (e.2.2.2.2.2.2 (L*y)).1
  have g := f.comp (H.prodMk ((l.comp H).mul t))
  have q := (a.direction (e.2.2.2.2.2.2 0).1).comp (H.prodMk tendsto_const_nhds)
  have z := ((spin_c.tendsto _).comp (((c.tendsto _).comp (t.const_mul L)).const_mul σ))
  apply b (L*y)
  simpa only [Function.comp_def] using
    tendsto_nhds_unique g ((z.mul q).neg.congr fun n => (k (ψ n)).symm)

end Convergence

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Convergence.avoid_antipode
