import SolitonClassification.Gap.PolynomialSize

/-! # Degree bounds for the phase loads and slow vector field. -/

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

namespace Size

theorem a : Size 0 (fun s _ => s.p.a) := by
  apply start (C:=1)
  intro s _
  rw [abs_of_pos s.p.ap]
  exact s.p.a_le

theorem b : Size 0 (fun s _ => s.p.b) := by
  apply start (C:=10^128)
  exact fun s _ => s.p.pitch.trans (mul_le_of_le_one_right (by norm_num) s.p.a_le)

theorem driveX : Size 0 (fun s => wx s.A s.p.a s.p.b) :=
  ((a.sub (const 1)).mul (wave u)).add (b.mul (wave vW))

theorem driveY : Size 0 (fun s => wy s.A s.p.a s.p.b) :=
  ((a.sub (const 1)).neg.mul (wave vW)).add (b.mul (wave u))

theorem load : Size 1 (fun s => s.A.sample L) :=
  (x.mul (wave vW)).add (y.mul (wave u))

theorem radial : Size 1 (fun s => s.A.sample W) := (wave vW).mul load

theorem bearing : Size 1 (fun s => s.A.sample R) := (wave u).mul load

theorem pulse : Size 1 (fun s => s.A.sample fast) := ((wave U).mul load).scale (1/2)

theorem along : Size 2 (fun s => dx s.A s.p.a s.p.b) :=
  ((((wave u).raise (by decide : 0≤2)).sub (y.mul bearing)).add
    ((x.div 2).mul radial)).add (driveX.raise (by decide))

theorem normal : Size 2 (fun s => dy s.A s.p.a s.p.b) :=
  ((((wave vW).neg.raise (by decide : 0≤2)).add (x.mul bearing)).add
    ((y.div 2).mul radial)).add (driveY.raise (by decide))

end Size

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.Size.along
#print axioms ClosedSimilarity.Limits.Selected.Gap.Size.normal
