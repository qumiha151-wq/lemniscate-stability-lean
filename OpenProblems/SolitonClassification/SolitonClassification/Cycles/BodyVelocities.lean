import SolitonClassification.Cycles.ReducedField

/-! # Average at zero perturbation and exact samples at every finite count -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Cycles
open Reflection SlowStress Mirror

def center (H : ℝ) : Control := ((H,0),0,0)
def vector (m : ℝ) (z : Body) : Body :=
  ((m*(γ+(z.1.1^2-z.1.2^2)/3),m*(2*z.1.1*z.1.2/3)),m*(-z.2*(2*z.1.1/3)))

def sample (m a b x y w θ : ℝ) : Body :=
  ((m*(atPhase (X₁ x y) θ+(a*atPhase u θ+b*atPhase vW θ)),
    m*(atPhase (X₂ x y) θ+(-a*atPhase vW θ+b*atPhase u θ))),
    m*(-w*atPhase (W x y) θ))

theorem in_arena (H : ℝ) {z : Body} (i : 0<z.2) : (center H,z)∈arena :=
  region_zero H (z:=lift z) i

theorem pick3 (n : Index) (s : ℝ) (v : TripleWave) :
    sampler.pick n s v=((phaseSampler.pick n s v.1.1,phaseSampler.pick n s v.1.2),
      phaseSampler.pick n s v.2) := rfl

theorem averaged (H : ℝ) {z : Body} (i : 0<z.2) (s : ℝ) :
    sampler.pick ⊤ s (force3 (center H,z))=vector (H/z.2) z := by
  rw [pick3,force3,show embed (center H,z)=((H,0),lift z) from rfl,
    clock_zero H (z:=lift z) i]
  have e (f : Wave) : phaseSampler.pick ⊤ s f=avg f := rfl
  simp only [weigh3,waves3,center,lift,e,neg_zero,zero_smul,add_zero,smul_mul_assoc,one_mul,
    map_smul,smul_eq_mul,horizontal,Reflection.vertical,Reflection.stress,vector]

theorem sampled (j : ℕ) (H ε a b x y w s : ℝ)
    (t : (((H,ε),a,b),(x,y),w)∈arena) :
    sampler.pick j s (force3 (((H,ε),a,b),(x,y),w))=
      sample (H/(w+ε*atPhase (fast x y) (phase j*s))) a b x y w (phase j*s) := by
  have e (f : Wave) : phaseSampler.pick j s f=atPhase f (phase j*s) := rfl
  rw [pick3,force3]
  have k : embed (((H,ε),a,b),(x,y),w)∈Reflection.region := t
  simp only [weigh3,waves3,e,at_mul,at_add,at_scale,clock_at k,sample]
  rfl

end Cycles

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.averaged
#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.sampled
