import SolitonClassification.Reflection.SlowMeans

/-! # Exact phase and mean equations for the same five variables -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Reflection
open SlowStress

def velocity (m x y w ψ : ℝ) : State :=
  ((m*(γ+(x^2-y^2)/3),m*(2*x*y/3)),
    (m*(-w*(2*x/3)),m*(-y/3)),m/w*projection x y ψ)

def actual (m x y w ψ θ : ℝ) : State :=
  ((m*atPhase (X₁ x y) θ,m*atPhase (X₂ x y) θ),
    (m*(-w*atPhase (W x y) θ),m*(atPhase (B₂ x y) θ/2)),m/w*atPhase (signal x y ψ) θ)

theorem at_top (H x y w ψ J s : ℝ) (p : 0<w) :
    readFive.pick ⊤ s (field ((H,0),((x,y),(w,ψ),J)))=velocity (H/w) x y w ψ := by
  rw [pick_five,field,clock_zero H p]
  have e (z : Wave) : phaseSampler.pick ⊤ s z=avg z := rfl
  simp only [weigh,forcing,e,smul_mul_assoc,one_mul,map_smul,smul_eq_mul,horizontal,
    vertical,stress,Response.heading_mean,signal_avg,velocity]
  ext <;> ring

theorem at_count (j : ℕ) (H ε x y w ψ J s : ℝ)
    (b : ((H,ε),((x,y),(w,ψ),J))∈region) :
    readFive.pick j s (field ((H,ε),((x,y),(w,ψ),J)))=
      actual (H/(w+ε*atPhase (fast x y) (phase j*s))) x y w ψ (phase j*s) := by
  have e (z : Wave) : phaseSampler.pick j s z=atPhase z (phase j*s) := rfl
  rw [pick_five,field]
  simp only [weigh,forcing,e,at_mul,at_scale,clock_at b,actual,denom,at_add]
  have d : atPhase (constant w) (phase j*s)=w := rfl
  rw [d]
  ext <;> ring

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.at_top
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.at_count
