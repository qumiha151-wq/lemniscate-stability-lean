import SolitonClassification.Limits.OrbitSamples

/-! # Normalize both components of the load by the square root of stress -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Exponential
open Branch

namespace Orbit
variable {p : Circuit} (g : p.slow.Chart)

def s (p : Circuit) (t : ℝ) := √(p.slow.w t)
def X (p : Circuit) (o : Bool) (t : ℝ) := sign o*p.along t/s p t
def Y (p : Circuit) (t : ℝ) := p.across t/s p t

theorem root_sq (p : Circuit) (t : ℝ) : s p t ^ 2=p.slow.w t :=
  Real.sq_sqrt (p.slow.w_nn _)

theorem s_pos (g : p.slow.Chart) (t : ℝ) : 0<s p t := Real.sqrt_pos.mpr (g.live t)

theorem X_cont (g : p.slow.Chart) (o : Bool) : Continuous (X p o) := by
  have h : Continuous p.along :=
    continuous_iff_continuousAt.mpr fun t => (p.along_d (g.live t)).continuousAt
  exact (continuous_const.mul h).div p.slow.w_c.sqrt (fun t => (s_pos g t).ne')

theorem Y_cont (g : p.slow.Chart) : Continuous (Y p) := by
  have h : Continuous p.across :=
    continuous_iff_continuousAt.mpr fun t => (p.across_d (g.live t)).continuousAt
  exact h.div p.slow.w_c.sqrt (fun t => (s_pos g t).ne')

def basic (h : Bool → ℝ → ℝ) (c : ∀ o, Continuous (h o)) : Test := fun o =>
  ⟨fun t => h o t • (1:Wave), (c o).smul continuous_const⟩

theorem basic_plain (h : Bool → ℝ → ℝ) (c : ∀ o, Continuous (h o)) :
    Plain (basic h c) := fun o t => ⟨h o t,rfl⟩

def frame : Frame where
  x := basic (X p) (X_cont g)
  y := basic (fun _ => Y p) (fun _ => Y_cont g)
  a := p.a
  ap := p.ap
  cap := p.a_le
  px := basic_plain _ _
  py := basic_plain _ _

theorem read_x (o : Bool) (t : ℝ) : read g o t (frame g).x=X p o t :=
  mul_one _

theorem read_y (o : Bool) (t : ℝ) : read g o t (frame g).y=Y p t :=
  mul_one _

def energy (p : Circuit) (o : Bool) (t : ℝ) := X p o t^2+Y p t^2+3*p.a*γ

theorem read_E (o : Bool) (t : ℝ) : read g o t (frame g).E=energy p o t := by
  rw [Frame.E,map_add,map_add,map_pow,map_pow,read_x,read_y,map_smul,map_one,smul_eq_mul,mul_one]
  rfl

end Orbit

end Exponential

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Exponential.Orbit.read_x
#print axioms ClosedSimilarity.Limits.Exponential.Orbit.read_E
