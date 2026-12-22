import Migration.Carrier.Macro.DualDifferentiation

/-! # Assemble the classical periodic test fields required by the moving energy -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Macro

open Frequency Evolution

variable {a b : ℝ} {A : Slot → Slot → Paths a b}
  {w v : Slot → Paths a b} {t : ℝ} (l : a ≤ b)

theorem Spatial.neg (s : Spatial w) : Spatial (-w) := by
  intro k
  simpa only [OrderSum,Pi.neg_apply,norm_neg] using (s k)

theorem Terminal.varies (p : Terminal l A w) : Varies l w (-(adj A w)) :=
  fun i t ht => p.deriv i t ht

theorem field_zero (h : ∀ i, liftPath l (w i) t = 0) (e : Bool) (x : ℝ) :
    field l w e t x = 0 := by simp [field,series,samples,h]

def dualField (p : Terminal l A w) (s : Spatial w) (q : Spatial (adj A w)) (e : Bool) :
    Field a b where
  u := field l w e
  x := field l (dxPath w) e
  xx := field l (dxPath (dxPath w)) e
  y := field l (-(adj A w)) e
  z := field l (dxPath (-(adj A w))) e
  cu := s.field_cont l e
  cx := s.dx.field_cont l e
  cxx := s.dx.dx.field_cont l e
  cy := q.neg.field_cont l e
  cz := q.neg.dx.field_cont l e
  xu := s.field_x l e
  x2 := s.dx.field_x l e
  xy := q.neg.field_x l e
  tu _ ht := (p.varies l).field_t l s q.neg e ht
  tx _ ht := ((p.varies l).dx l).field_t l s.dx q.neg.dx e ht
  pu := s.field_cycle l e
  px := s.dx.field_cycle l e
  py := q.neg.field_cycle l e
  left := field_zero l p.left e
  right := field_zero l p.right e

theorem Spatial.unique (s : Spatial w) (u : ∀ e t, t ∈ Icc a b → ∀ x, field l w e t x = 0) :
    w = 0 := by
  funext i
  ext t
  have y := congrFun (s.field_cf l i.1 t) (-i.2)
  rw [show field l w i.1 t = fun _ => 0 from funext (u _ _ t.property),samples,
    neg_neg,Prod.mk.eta,liftPath_eq] at y
  simpa [cf,avg] using y.symm

end Macro

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Macro.Spatial.unique
#print axioms MigrationGeometry.Carrier.Macro.dualField
