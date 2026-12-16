import SolitonClassification.MomentPhysical
import SolitonClassification.MomentNecessary

noncomputable section
open Set Filter MvPolynomial
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

namespace Images

open SolitonClassification.Rotating.NormalEvolution
open MeasureTheory

variable {c : ClosedUnitFrenetCurve} {X Y : Position}

theorem Flow.origin (h : Flow c X Y) (s : ℝ) : position X Y 0 s=pos c s := by
  rw [position,h.initialX,h.initialY,pos]

theorem Flow.close (h : Flow c X Y) {t : ℕ → ℝ}
    (p : ∀ n, 0<t n) (z : Tendsto t atTop (𝓝 0)) :
    Close c (fun n => position X Y (t n)) := by
  constructor
  · intro n s
    simp only [position,h.closedX _ (p n).le s,h.closedY _ (p n).le s]
  · intro φ d u s l
    let f := fun v : ℝ × ℝ => position X Y v.1 v.2
    have g : ContinuousOn f (Ici 0 ×ˢ univ) := by
      unfold f position plane
      exact (Complex.continuous_ofReal.comp_continuousOn h.smoothX.continuousOn).add
        ((Complex.continuous_ofReal.comp_continuousOn h.smoothY.continuousOn).mul continuousOn_const)
    have a : Tendsto (fun n => (t (φ n),u n)) atTop
        (𝓝[Ici (0:ℝ) ×ˢ (univ : Set ℝ)] (0,s)) := by
      apply tendsto_nhdsWithin_iff.mpr
      exact ⟨(z.comp d.tendsto_atTop).prodMk_nhds l,
        Eventually.of_forall fun n => ⟨(p _).le,mem_univ _⟩⟩
    rw [←h.origin]
    exact (g (0,s) ⟨show (0:ℝ)≤0 from le_rfl,mem_univ s⟩).tendsto.comp a

theorem Flow.instant (h : Flow c X Y) {t : ℕ → ℝ}
    (p : ∀ n, 0<t n) (z : Tendsto t atTop (𝓝 0)) :
    Instant c t (fun n => position X Y (t n)) (velocity c) := by
  refine ⟨h.close p z,p,z,fun s => ?_,velocity_normal c⟩
  have d : Tendsto t atTop (𝓝[Ici (0:ℝ) \ {0}] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨z,Eventually.of_forall fun n => ⟨(p n).le,(p n).ne'⟩⟩
  have r := (hasDerivWithinAt_iff_tendsto_slope.mp (h.slope s)).comp d
  simpa only [Function.comp_def,slope_def_module,sub_zero,h.origin] using r

/-- Arbitrarily close positive times with a common unlabelled template. -/
def Early (X Y : Position) :=
  ∃ t : ℕ → ℝ, (∀ n, 0<t n) ∧ Tendsto t atTop (𝓝 0) ∧
    Returns (fun n => position X Y (t n))

theorem Flow.fits (h : Flow c X Y) (r : Early X Y) : Solves c := by
  obtain ⟨t,p,z,q⟩ := r
  exact necessary (h.instant p z) q

end Images

end ClosedSimilarity.ShapeMoments
#print axioms ClosedSimilarity.ShapeMoments.Images.Flow.close
#print axioms ClosedSimilarity.ShapeMoments.Images.Flow.instant
#print axioms ClosedSimilarity.ShapeMoments.Images.Flow.fits
