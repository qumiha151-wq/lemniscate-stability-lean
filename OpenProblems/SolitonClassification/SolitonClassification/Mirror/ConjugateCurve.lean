import SolitonClassification.Mirror.ShortOrder

/-! # Reflecting a closed Frenet profile while keeping its arclength and stress -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Mirror
open Reflection SlowStress

def conjugateCurve (c : ClosedUnitFrenetCurve) : ClosedUnitFrenetCurve where
  period := c.period
  period_pos := c.period_pos
  x := c.x
  y := -c.y
  tx := c.tx
  ty := -c.ty
  k := -c.k
  v := -c.v
  w := -c.w
  dx := c.dx
  dy s := (c.dy s).neg
  dtx s := (c.dtx s).congr_deriv (by simp)
  dty s := (c.dty s).neg.congr_deriv (by simp)
  dk s := (c.dk s).neg
  dv s := (c.dv s).neg
  continuous_w := c.continuous_w.neg
  unit s := by simpa using c.unit s
  periodic_x := c.periodic_x
  periodic_y s := congrArg Neg.neg (c.periodic_y s)
  periodic_tx := c.periodic_tx
  periodic_ty s := congrArg Neg.neg (c.periodic_ty s)
  periodic_k s := congrArg Neg.neg (c.periodic_k s)
  periodic_v s := congrArg Neg.neg (c.periodic_v s)

theorem conjugate_stress (c : ClosedUnitFrenetCurve) (s : ℝ) :
    Radius.stress (conjugateCurve c) s=Radius.stress c s := by
  simp [Radius.stress,conjugateCurve]

def conjugate (p : Profile) : Profile where
  c := conjugateCurve p.c
  a := p.a
  b := -p.b
  o := p.o
  law s := by
    have u := load_eq p s
    rw [ClosedUnitFrenetCurve.positionForce_eq]
    simp only [ClosedUnitFrenetCurve.force,ClosedUnitFrenetCurve.normalSupport,
      ClosedUnitFrenetCurve.tangentSupport,conjugateCurve,Pi.neg_apply] at u ⊢
    linear_combination -u
  normalized := by rw [neg_sq];exact p.normalized
  varies := by
    rintro ⟨k,v⟩
    exact p.varies ⟨-k,fun s => neg_eq_iff_eq_neg.mp (v s)⟩
  peak s := by rw [conjugate_stress,conjugate_stress];exact p.peak _

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.conjugate_stress
#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.conjugate
