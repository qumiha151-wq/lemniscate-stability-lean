import SolitonClassification.Sheets.AtPhase

/-! # One equation for a whole turn, an integer number of waves, or a half wave -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Sheets
open Cycles Cycles.Discrete Reflection SlowStress Mirror
variable {p : Profile} (g : p.slow.Chart)

def input (p : Profile) (T : ℝ) : Control := ((T,p.H⁻¹),p.a-1,p.b)

def chartArc (d r T s : ℝ) := frameAt g r (T*s+d)

theorem admissible (k : Safe g) (T r s : ℝ) : (input p T,frameAt g r s)∈tube := k 0 s

theorem actual_d {d θ : ℝ} (v : At p d θ) (r s T : ℝ)
    (b : Sampler Wave ℝ) (j : Index)
    (u : ∀ f, b.pick j s f=atPhase f (p.slow.rate*T*s+θ))
    (l : (input p T,chartArc g d r T s)∈tube) :
    HasDerivAt (chartArc g d r T)
      ((read4 b).pick j s (force4 (input p T,chartArc g d r T s))) s := by
  have e := (frame_d g r (T*s+d)).scomp s
    (((hasDerivAt_id' s).const_mul T).add_const d)
  rw [mul_one,v.gain,scale_vel,v.velocity,←mul_assoc] at e
  rw [input,read_at _ _ _ _ u _ _ _ _ _ l]
  exact e

theorem actual_solution (k : Safe g) {d θ : ℝ} (v : At p d θ) (r T : ℝ)
    (b : Sampler Wave ℝ) (j : Index)
    (u : ∀ s f, b.pick j s f=atPhase f (p.slow.rate*T*s+θ)) :
    (read4 b).Solves force4 tube j (input p T) (frameAt g r d) (chartArc g d r T) :=
  ⟨by rw [chartArc,mul_zero,zero_add],fun s _ => admissible g k _ _ _,
    fun s _ => (actual_d g v r s T b j (u s) (admissible g k _ _ _)).hasDerivWithinAt⟩
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.actual_solution
