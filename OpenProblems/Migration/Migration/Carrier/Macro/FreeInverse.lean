import Migration.Carrier.Macro.JointSelection

/-! # The free-end theorem in the principal frame on any fixed nonempty time interval -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Macro

open Frequency Evolution
variable {a b d : ℝ} {D : Law a b d}
  {L K P : ContinuousData a b →L[ℂ] ContinuousData a b}
  {l : a ≤ b}

theorem Law.free_inverse (D : Law a b d) (h : a < b) : Nonempty (Inverse D) := by
  obtain ⟨L,u⟩ := spatial_exists D (supTimes a b)
  obtain ⟨A,v⟩ := spatial_exists D (massTimes a b)
  obtain ⟨Q,q⟩ := continuous_inverse h u
  obtain ⟨J,j⟩ := lift_exists 0 (incl a b)
  obtain ⟨Z,z⟩ := lift_exists 2 (ContinuousLinearMap.id ℂ (Paths a b))
  obtain ⟨P,p⟩ := (D.trial_gain h.le (supScale a b)).weighted
  obtain ⟨U,e⟩ := (D.trial_trace h.le).assemble
  obtain ⟨B,w⟩ := (D.trial_gain h.le (massScale a b)).weighted
  obtain ⟨K,k⟩ := (D.remainder_gain h.le (supTimes a b)).assemble
  obtain ⟨M,m⟩ := (D.remainder_gain h.le (massTimes a b)).assemble
  obtain ⟨H,o⟩ := (D.remainder_gain h.le (massTimes a b)).weighted
  obtain ⟨Y,y⟩ := (D.remainder_trace h.le).weighted
  exact select_common (G:=Y.comp H) u v j z (continuous_trial u p k) q
    (integral_trial v e w m) (agree_trace p e j z) (agree_weight p w j)
    (defect_incl k m j) (twice_integral m o y j) (twice_continuous k m o y j)

end Macro

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Macro.Law.free_inverse
