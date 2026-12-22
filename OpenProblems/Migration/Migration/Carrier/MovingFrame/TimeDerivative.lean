import Migration.Carrier.MovingFrame.PhysicalTime

/-! # Physical time differentiation on the open interval retains both endpoints -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace MovingFrame

open Frequency Evolution Macro
variable {a b d : ℝ} {w : ℤ → ℂ} {p k r : ℕ}

variable (l : a ≤ b) {f g : ContinuousData a b}

def Differentiates (l : a ≤ b) (p : ℕ) (f g : ContinuousData a b) :=
  ∀ e t, t ∈ Ioo a b → ∀ x,
    HasDerivAt (fun s => val l p 0 f e s x) (val l 0 0 g e t x) t

theorem Motion.derivative (h : Motion p f g) : Differentiates l p f g := by
  intro e t ht x
  let z := fun s => val l 0 0 g e s x
  have c : Continuous z := time_cont l 0 g e x
  have d := intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable a t)
    (c.stronglyMeasurableAtFilter ..) c.continuousAt
  apply (d.add_const (val l p 0 f e a x)).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
  exact sub_eq_iff_eq_add.mp (h.integrated l e ⟨u,Ioo_subset_Icc_self hu⟩ x)

theorem Differentiates.motion (h : Differentiates l p f g) : Motion p f g := by
  apply Integrated.motion l
  intro e v x
  symm
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le v.property.1
    (time_cont l p f e x).continuousOn
    (fun t u => h e t ⟨u.1,u.2.trans_le v.property.2⟩ x)
    ((time_cont l 0 g e x).intervalIntegrable ..)

theorem motion_iff : Motion p f g ↔ Differentiates l p f g :=
  ⟨fun h => h.derivative l,fun h => h.motion l⟩

end MovingFrame

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.MovingFrame.motion_iff
