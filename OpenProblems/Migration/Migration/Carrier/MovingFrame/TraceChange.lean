import Migration.Carrier.MovingFrame.CommonOperator

/-! # The frame change commutes with both traces -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace MovingFrame

open Frequency Evolution Macro
variable {a b d : ℝ} {w : ℤ → ℂ} {p k r : ℕ}

variable {M : Mat} {q : ℕ} {L : ContinuousData a b →L[ℂ] ContinuousData a b}
  {A : IntegralData a b →L[ℂ] IntegralData a b}
  {J : ContinuousData a b →L[ℂ] IntegralData a b}

variable {P : System} {F : Frame a b d}
  {U Z X Y : ContinuousData a b →L[ℂ] ContinuousData a b}
  {H : IntegralData a b →L[ℂ] ContinuousData a b}
  {T B W : IntegralData a b →L[ℂ] IntegralData a b}

namespace Frame
variable (G : Macro.Inverse (F.law P))

theorem weight_match
    (r : Term 2 2 0 F.R (supTimes a b) X) (m : Term 2 2 0 F.R (massTimes a b) B)
    (j : Term 0 0 0 F.S (supTimes a b) Y) (s : Term 0 0 0 F.S (massTimes a b) W)
    (f : ContinuousData a b) :
    (B.comp (G.mass.comp W)) (G.inc f) = G.inc ((X.comp (G.sup.comp Y)) f) := by
  simp only [ContinuousLinearMap.comp_apply,j.inclusion s G.inc_map,G.match_mass,
    r.inclusion m G.inc_map]

theorem trace_match
    (r : Term 2 2 0 F.R (supTimes a b) X) (z : Term 0 0 0 F.R (supTimes a b) Z)
    (j : Term 0 0 0 F.S (supTimes a b) Y) (s : Term 0 0 0 F.S (massTimes a b) W)
    (f : ContinuousData a b) (i : Slot) :
    get i ((Z.comp (G.trace.comp W)) (G.inc f)) = raw 2 i ((X.comp (G.sup.comp Y)) f) := by
  simp only [ContinuousLinearMap.comp_apply,j.inclusion s G.inc_map,G.match_trace]
  rw [← raw_zero]
  apply z.lowerOrder r
  intro k
  rw [raw_zero,G.drop_map]
  rfl

end Frame

end MovingFrame

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.MovingFrame.Frame.weight_match
#print axioms MigrationGeometry.Carrier.MovingFrame.Frame.trace_match
