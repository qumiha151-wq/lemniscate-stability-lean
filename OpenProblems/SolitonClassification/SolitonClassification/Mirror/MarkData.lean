import SolitonClassification.Mirror.CrestOrigin

/-! # Two physical initial parameters at a normal mark determine the similarity class -/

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

def markLoad (p : Profile) (x : ℝ) := p.H*p.slow.w x
def markRatio (p : Profile) (x : ℝ) := -(p.across x/√(p.slow.w x))/D
def markTime (p : Profile) (x : ℝ) (M : ℕ) := span M/markLoad p x

namespace Origin
variable {p : Profile} {x : ℝ} (o : Origin p x)
include o

theorem along : p.along x=0 := by
  have v : p.tangential x=0 := by
    change (p.a*p.c.tangentSupport _-p.b*p.c.normalSupport _)/p.A=0
    rw [o.normal.2,o.pure.1,mul_zero,zero_mul,sub_zero,zero_div]
  rw [Profile.along,v,o.vertical,mul_zero,zero_mul,sub_zero]

theorem across : p.across x=p.c.normalSupport (p.arcAt x)/p.A := by
  have e : p.slow.F x=p.c.force (p.arcAt x)/p.A := rfl
  rw [Profile.across,o.vertical,Motion.cosine,o.maximum,e,load_eq,o.pure.1,o.pure.2]
  ring

theorem load_pos : 0<markLoad p x := mul_pos p.Hp o.live

theorem load_eq_k : markLoad p x=p.c.k (p.arcAt x)^2/2 := by
  rw [markLoad,stress,relativeStress,mul_div_cancel₀ _ p.Hp.ne',Radius.stress,o.normal.1,
    zero_pow (by decide : (2:ℕ)≠0),add_zero,Real.sqrt_sq (by positivity)]

theorem normal_eq :
    p.c.normalSupport (p.arcAt x)= -D*markRatio p x*√(markLoad p x) := by
  rw [markRatio,o.across,markLoad,Real.sqrt_mul p.Hp.le]
  change _= -D*(-(_/p.A/√(p.slow.w x))/D)*(p.A*√(p.slow.w x))
  have := p.Ap
  have := Real.sqrt_pos.mpr o.live
  have := D_pos
  field_simp

end Origin

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.Origin.normal_eq
#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.Origin.load_eq_k
