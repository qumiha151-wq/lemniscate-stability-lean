import SolitonClassification.Limits.CircleObstruction

/-! # Local state, heading, and two scaled forcing parameters -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

namespace Response
open Averaging

/-- Body coordinates, stress, and the derivative of the slow clock. -/
abbrev Body := (ℝ × ℝ) × ℝ × ℝ
/-- The small parameter and the two similarity defects divided by its square. -/
abbrev Forcing := ℝ × ℝ × ℝ
abbrev Input := (Body × ℝ) × Forcing

def body (x y w m : ℝ) : Body := ((x,y),w,m)
def rest (q : ℝ) := body 0 q 1 1
def base (q ψ : ℝ) : Input := ((rest q,ψ),0)
def tangent (q : ℝ) (z : Phased.State) :=
  body (Phased.X z) (bend q z) (Phased.W z) (-Phased.W z)
def lift (q : ℝ) (z : Phased.State) (d : ℝ) : Input := ((tangent q z,d),0)

def twist (p : Body) := (p.2.2/2) • B₂ p.1.1 p.1.2
def height (p : Input) := p.1.1.2.1
def mult (p : Input) : ℂ := (p.1.1.2.2:ℂ)*spin (2*p.1.2)
def wr (p : Forcing) := p.2.1 • u+p.2.2 • vW
def wi (p : Forcing) := (-p.2.1) • vW+p.2.2 • u

theorem heading_mean (x y : ℝ) : avg (B₂ x y)= -2*y/3 := by
  have v := (H₄_d x y).mean
  rwa [map_sub,avg_const,sub_eq_zero] at v

theorem twist_mean (p : Body) : avg (twist p)= -p.2.2*p.1.2/3 := by
  rw [twist,map_smul,heading_mean,smul_eq_mul];ring

theorem twist_cd : ContDiff ℝ ω twist := by unfold twist B₂ R L;fun_prop

theorem twist_at (x y w m t : ℝ) :
    atPhase (twist (body x y w m)) t=m*(atPhase (B₂ x y) t/2) := by
  rw [twist,at_scale];simp only [body];ring

end Response

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Response.heading_mean
#print axioms ClosedSimilarity.Limits.Selected.Response.twist_mean
#print axioms ClosedSimilarity.Limits.Selected.Response.twist_cd
#print axioms ClosedSimilarity.Limits.Selected.Response.twist_at
