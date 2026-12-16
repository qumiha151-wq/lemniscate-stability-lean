import SolitonClassification.ArcLift

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments.Shooting
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

abbrev Pair := Data × P

/-- Subtract the frozen integral so the linearization is the identity
at zero time, including in the time direction. -/
def nonlinear (w : P) (q : Pair) : Pair := (0, sweep q.1.1 q.2 - w)
def residual (w : P) (q : Pair) : Pair := q - q.1.2.2 • nonlinear w q
def target (w : P) (p : Data) : Pair := (p, flat p.2.1 + p.2.2 • w)

theorem nonlinear_smooth (w : P) : ContDiff ℝ ω (nonlinear w) := by
  unfold nonlinear
  exact contDiff_const.prodMk ((analytic_sweep.comp
    (contDiff_fst.fst.prodMk contDiff_snd)).sub contDiff_const)

theorem residual_smooth (w : P) : ContDiff ℝ ω (residual w) :=
  contDiff_id.sub (contDiff_fst.snd.snd.smul (nonlinear_smooth w))

theorem target_smooth (w : P) : ContDiff ℝ ω (target w) :=
  contDiff_id.prodMk ((analytic_flat.comp contDiff_snd.fst).add
    (contDiff_snd.snd.smul contDiff_const))

theorem residual_linear {q : Pair} (h : q.1.2.2=0) (w : P) (k : w=sweep q.1.1 q.2) :
    HasFDerivAt (residual w) ((ContinuousLinearEquiv.refl ℝ Pair) : Pair →L[ℝ] Pair) q := by
  have a : nonlinear w q=0 := by simp [nonlinear,k]
  have c := ((nonlinear_smooth w).differentiable (by simp) q).hasFDerivAt
  have i := hasFDerivAt_id (𝕜:=ℝ) q
  have r := i.sub (i.fst.snd.snd.smul c)
  apply r.congr_fderiv
  apply ContinuousLinearMap.ext
  intro z
  simp [h,a]

end ClosedSimilarity.ShapeMoments.Shooting
#print axioms ClosedSimilarity.ShapeMoments.Shooting.residual_linear
