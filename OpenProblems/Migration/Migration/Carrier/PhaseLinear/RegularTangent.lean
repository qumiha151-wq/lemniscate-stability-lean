import Migration.Carrier.PhaseLinear.TimeExtension

/-! # A global nonvanishing periodic coefficient from any regular phase slab -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace PhaseLinear

open Frequency Evolution Macro MovingFrame
variable {a b d t x ε : ℝ} {Y : ℝ → ℝ → ℂ}

structure Tangent where
  Z : Factor
  nonzero : ∀ p, Z.fn p ≠ 0

def Tangent.Fits (D : Tangent) (Y : ℝ → ℝ → ℂ) (a b : ℝ) :=
  ∀ t ∈ Icc a b, D.Z.atTime t = Modulation.da Y t

theorem regular_tangent (s : 0 < ε) (l : a ≤ b)
    (h : Modulation.RegularOn Y (Icc (a-ε) (b+ε))) (v : Modulation.Cyclic Y) :
    ∃ D : Tangent, D.Fits Y a b := by
  let f := Function.uncurry (Modulation.da Y)
  let g := fun p : ℝ × ℝ => f (restrictTime a b ε p.1,p.2)
  have r : SmoothFamily g :=
    ⟨restrict_contDiff (f:=f) s l (fun t z x => Modulation.da_smooth (h.smooth t z x)),
      fun t x => v.spatial (restrictTime a b ε t) x⟩
  refine ⟨⟨⟨g,r⟩,fun p => h.regular _ (restrict_mem s l p.1) p.2⟩,?_⟩
  intro t ht
  change Modulation.da Y (restrictTime a b ε t) = _
  rw [restrict_eq s ht]

theorem Tangent.Fits.deriv {D : Tangent} (v : D.Fits Y a b) (h : t ∈ Icc a b) (x : ℝ) :
    D.Z.dx.atTime t x = Modulation.da (Modulation.da Y) t x := by
  rw [← (D.Z.deriv t x).deriv,v t h]
  rfl

theorem Tangent.nz (D : Tangent) (t x : ℝ) : D.Z.atTime t x ≠ 0 :=
  D.nonzero _

end PhaseLinear

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.PhaseLinear.regular_tangent
#print axioms MigrationGeometry.Carrier.PhaseLinear.Tangent.Fits.deriv
