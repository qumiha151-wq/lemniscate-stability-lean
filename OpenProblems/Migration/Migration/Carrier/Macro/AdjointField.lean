import Migration.Carrier.Macro.StripRigidity

/-! # The regularity needed for the free-end adjoint estimate -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Macro

structure Field (a b : ℝ) where
  u : ℝ → ℝ → ℂ
  x : ℝ → ℝ → ℂ
  xx : ℝ → ℝ → ℂ
  y : ℝ → ℝ → ℂ
  z : ℝ → ℝ → ℂ
  cu : Continuous (Function.uncurry u)
  cx : Continuous (Function.uncurry x)
  cxx : Continuous (Function.uncurry xx)
  cy : Continuous (Function.uncurry y)
  cz : Continuous (Function.uncurry z)
  xu : ∀ t r, HasDerivAt (u t) (x t r) r
  x2 : ∀ t r, HasDerivAt (x t) (xx t r) r
  xy : ∀ t r, HasDerivAt (y t) (z t r) r
  tu : ∀ t ∈ Ioo a b, ∀ r, HasDerivAt (fun v => u v r) (y t r) t
  tx : ∀ t ∈ Ioo a b, ∀ r, HasDerivAt (fun v => x v r) (z t r) t
  pu : ∀ t, Function.Periodic (u t) (2*π)
  px : ∀ t, Function.Periodic (x t) (2*π)
  py : ∀ t, Function.Periodic (y t) (2*π)
  left : ∀ r, u a r = 0
  right : ∀ r, u b r = 0

structure Reciprocal (a b M T L : ℝ) (c : ℝ → ℝ → ℝ) where
  w : ℝ → ℝ → ℝ
  d : ℝ → ℝ → ℝ
  cw : Continuous (Function.uncurry w)
  cd : Continuous (Function.uncurry d)
  td : ∀ t ∈ Ioo a b, ∀ r, HasDerivAt (fun v => w v r) (d t r) t
  pos : ∀ t ∈ Ioo a b, ∀ r, 0 < w t r
  inv : ∀ t ∈ Ioo a b, ∀ r, w t r * c t r = 1
  lower : ∀ t ∈ Ioo a b, ∀ r, -T*w t r ≤ d t r
  upper : ∀ t ∈ Ioo a b, ∀ r, w t r * M ≤ L
  nn : 0 ≤ M ∧ 0 ≤ T ∧ 0 ≤ L

variable {a b M T L s t : ℝ} {c : ℝ → ℝ → ℝ}

theorem Field.end_x (f : Field a b) (h : ∀ r, f.u t r = 0) (r : ℝ) : f.x t r = 0 :=
  (f.xu t r).unique ((hasDerivAt_const r (0:ℂ)).congr_of_eventuallyEq
    (Eventually.of_forall h))

theorem Reciprocal.growth_pos (g : Reciprocal a b M T L c) : 0 < growth M T L := by
  obtain ⟨m,t,l⟩ := g.nn
  unfold growth
  positivity

end Macro

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Macro.Field.end_x
#print axioms MigrationGeometry.Carrier.Macro.Reciprocal.growth_pos
