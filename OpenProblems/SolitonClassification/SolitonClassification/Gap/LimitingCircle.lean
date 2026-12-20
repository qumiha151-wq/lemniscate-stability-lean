import SolitonClassification.Gap.CompactObservation

/-! # The limiting circle and its collapsed outer component -/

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

theorem transverse (a : Aligned s k) : o.Y=k*o.Q :=
  tendsto_nhds_unique o.loadY (((a.raw t).mul o.zoom).congr fun n => ((s n).scaled_y _).symm)

theorem split (a : Regime s) : o.R*o.Q=0 :=
  tendsto_nhds_unique (o.radius.mul o.zoom) (a.thin.congr fun n => ((s n).rq _).symm)

theorem balance (a : Aligned s k) : o.X^2+o.Y^2+3*γ*o.R^2=k^2 := by
  rw [a.square]
  exact tendsto_nhds_unique (((o.loadX.pow 2).add (o.loadY.pow 2)).add
    ((o.radius.pow 2).const_mul (3*γ))) ((a.energy t).congr fun n => ((s n).scaled_energy _).symm)

theorem circle (a : Aligned s k) :
    (o.Q*o.X)^2+(o.Q*o.Y)^2=k*(o.Q*o.Y) := by
  have v : (o.R*o.Q)^2=0 := by rw [o.split a.toRegime];norm_num
  linear_combination o.Q^2*(o.balance a)-3*γ*v-k*o.Q*(o.transverse a)

theorem x (a : Regime s) :
    Tendsto (fun n => (s n).aX (t n)) atTop (𝓝 (o.Q*o.X)) := by
  have h := a.cap.mul_const ceiling
  rw [zero_mul] at h
  exact tends_by_sub (tends_zero h fun n => (s n).scaled_close ((s n).x_error _)) (o.zoom.mul o.loadX)

theorem y (a : Regime s) :
    Tendsto (fun n => (s n).aY (t n)) atTop (𝓝 (o.Q*o.Y)) := by
  have h := a.cap.mul_const ceiling
  rw [zero_mul] at h
  exact tends_by_sub (tends_zero h fun n => (s n).scaled_close ((s n).y_error _)) (o.zoom.mul o.loadY)

end Spot

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.Spot.circle
#print axioms ClosedSimilarity.Limits.Selected.Gap.Spot.x
#print axioms ClosedSimilarity.Limits.Selected.Gap.Spot.y
