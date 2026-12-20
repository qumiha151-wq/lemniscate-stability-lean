import SolitonClassification.Limits.CorrectedSquare

/-! # An actual periodic support in the phase-corrected variables -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

namespace Physical
open Exponential.Orbit
variable {p : Exponential.Circuit} (g : p.slow.Chart)

def arc : Arc := ⟨X p true, Y p, p.slow.w, θ g true, cumulative p.slow.twist⟩

def ex (p : Exponential.Circuit) (t : ℝ) :=
  (p.a-1)*p.slow.cosine t+p.b*p.slow.v t
def ey (p : Exponential.Circuit) (t : ℝ) :=
  -(p.a-1)*p.slow.v t+p.b*p.slow.cosine t

theorem at_u (t : ℝ) : atPhase u (θ g true t)=p.slow.cosine t := read_U g true t

theorem at_velocity (t : ℝ) : atPhase vW (θ g true t)=p.slow.v t := by
  simpa only [sign_true,one_mul] using! read_V g true t

theorem at_L (t : ℝ) : (arc g).sample L t=read g true t (frame g).Z := by
  rw [Exponential.Frame.Z,map_add,map_mul,map_mul,read_x,read_y,read_U,read_V,
    sign_true,one_mul,Arc.sample,L,at_add,at_scale,at_scale]
  simp only [arc,at_u,at_velocity]

theorem at_W (t : ℝ) : (arc g).sample W t=read g true t (frame g).W := by
  rw [Exponential.Frame.W,map_mul,read_V,sign_true,one_mul,←at_L,Arc.sample,W,at_mul]
  rw [mul_comm];exact congrArg (_*·) (at_velocity g t)

theorem at_R (t : ℝ) : (arc g).sample R t=read g true t (frame g).R := by
  rw [Exponential.Frame.R,map_mul,read_U,←at_L,Arc.sample,R,at_mul]
  rw [mul_comm];exact congrArg (_*·) (at_u g t)

theorem at_fast (t : ℝ) :
    (arc g).sample fast t=√2*read g true t (frame g).phase := by
  rw [Exponential.Frame.phase,map_smul,map_mul,read_M,smul_eq_mul,←at_L]
  simp only [Arc.sample,fast,U,at_scale,at_mul,arc]
  rw [show atPhase mW (θ g true t)=p.slow.m t from read_M g true t]
  ring

end Physical

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Physical.at_L
#print axioms ClosedSimilarity.Limits.Selected.Physical.at_W
#print axioms ClosedSimilarity.Limits.Selected.Physical.at_R
#print axioms ClosedSimilarity.Limits.Selected.Physical.at_fast
