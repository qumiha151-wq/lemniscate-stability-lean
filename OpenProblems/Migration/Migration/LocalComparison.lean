import Migration.LocalPhysical

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel
open Filter
open scoped Topology
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false


open PhysicalModes
namespace AngleRecovery

namespace Parametric

open Flow GeometricRate ProjectedAngle


namespace LocalRate


open AngularPiece

def logS (H : Series) (E : Cubic) := dcS H ++ slopeB E

def driftS (H V W : Series) (B : Cubic) :=
  diffS (diffS (prodS (dcS H) (shapeB B))
    (imagS (dcS (prodS (reS V) W)))) (slopeB B)

/-- The three remaining tests are univariate.  The drift test
only needs an upper bound, so its constant mode retains its sign. -/
structure Polys (H V W : Series) (b : Twin) : Prop where
  log : supAbs (logS H b.E) ≤ 1/100000
  drift : supOne (driftS H V W b.B) ≤ -(4/10^7)
  cap : supAbs (shapeB b.B) ≤ 1

theorem Polys.bounds {H V W : Series} {b : Twin} (h : Polys H V W b)
    {y : ℝ} (hy : |y| ≤ 1) :
    |average (realVal H y) + b.E.slope ((1+y)/2)| ≤ 1/100000 ∧
    average (realVal H y) * b.B.eval ((1+y)/2) -
      average (fun x => realVal V y x * (val W y x).im) -
      b.B.slope ((1+y)/2) ≤ -(4/10^7) ∧
    |b.B.eval ((1+y)/2)| ≤ 1 := by
  have a := (all_y _ hy).1.trans h.log
  have d := (all_y _ hy).2.trans h.drift
  have c := (all_y _ hy).1.trans h.cap
  rw [logS,val_append,Complex.add_re,dc_real,val_slopeB,Complex.ofReal_re] at a
  rw [driftS,val_diffS,val_diffS,Complex.sub_re,Complex.sub_re,dc_product,
    val_prodS,val_shapeB,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,
    sub_zero,dc_real,val_slopeB,Complex.ofReal_re] at d
  rw [val_shapeB,Complex.ofReal_re] at c
  exact ⟨a,d,c⟩

end LocalRate


end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.LocalRate.Polys.bounds
