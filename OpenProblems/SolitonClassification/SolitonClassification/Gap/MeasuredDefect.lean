import SolitonClassification.Gap.AngularForceLimit

/-! # Identify the residual of the actual derivative at the moving energy -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
open Branch
namespace Selected
open SlowStress
namespace Gap

namespace Spot
variable {s : ℕ → Support} {t : ℕ → ℝ} {k : ℝ} (o : Spot s t)

theorem local_projection (a : Aligned s k) :
    Tendsto (fun n => conj ((s n).E (t n))*(s n).force (t n)) atTop (𝓝 (conj o.Z*o.current k)) :=
  ((o.core a.toRegime).star.mul (o.localForce a)).congr fun n => ((s n).project _).symm

include o in
theorem actual (a : Aligned s k) :
    Tendsto (fun n => conj ((s n).E (t n))*(s n).force (t n)-
      (s n).correction drift k (t n)) atTop (𝓝 (-defect drift k)) := by
  have v := o.residual a drift (o.core a.toRegime)
  have l : Tendsto (fun n => (s n).flux drift (t n) ((s n).core (t n)))
      atTop (𝓝 (conj o.Z*o.current k)) :=
    ((o.core a.toRegime).star.mul (o.flux_one a)).congr fun n => ((s n).flux_linear _ _ _).symm
  have h := ((o.local_projection a).sub l).add v
  rw [sub_self,zero_add] at h
  exact h.congr fun n => sub_add_sub_cancel _ _ _

end Spot

namespace Aligned
variable {s : ℕ → Support} {k : ℝ} (a : Aligned s k)
include a

theorem projected (ε : ℝ) (p : 0<ε) :
    ∀ᶠ n in atTop, ∀ t, ‖conj ((s n).E t)*(s n).force t-
        (s n).correction drift k t+defect drift k‖ < ε := by
  apply a.uniform (P := fun s t => ‖conj (s.E t)*s.force t-s.correction drift k t+defect drift k‖ < ε)
  intro u t b o
  have h := ((o.actual b).add_const (defect drift k)).norm
  rw [neg_add_cancel,norm_zero] at h
  exact h.eventually_lt_const p

end Aligned

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.Spot.actual
#print axioms ClosedSimilarity.Limits.Selected.Gap.Aligned.projected
