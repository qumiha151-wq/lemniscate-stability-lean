import SolitonClassification.AxisReturnCertificate
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

noncomputable section
open Set Complex SolitonClassification.Rotating
open scoped ComplexConjugate
namespace ClosedSimilarity.AxisReturn.Sixfold.Geometry

private def position (z : State) : ℂ :=
  (⟨-z 2,z 3⟩:ℂ)*Complex.exp ((z 5:ℂ)*Complex.I)

def plotted (u : Triple) (s : ℝ) : ℂ := position (rotatingTrajectory (seed u) s)

theorem plotted_coord (u : Triple) (s : ℝ) :
    plotted u s=⟨-rotatingY (seed u) s,rotatingX (seed u) s⟩ := by
  apply Complex.ext <;> simp [plotted,position,rotatingX,rotatingY,profileX,profileY,
    rotatingP,rotatingQ,rotatingAngle,Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin,
    Complex.mul_re,Complex.mul_im] <;> ring

theorem plotted_reflect (u : Triple) (s : ℝ) :
    plotted u (-s)=conj (plotted u s) := by
  dsimp only [plotted]
  rw [show rotatingTrajectory (seed u) (-s)=flip (rotatingTrajectory (seed u) s) from
    symmetric_trajectory (u 1) (u 0) s]
  simp [position,flip,map_mul,←Complex.exp_conj,Complex.ext_iff]

theorem plotted_start (u : Triple) : plotted u 0=(u 0:ℂ) := by
  simp [plotted,position,seed,start,rotatingTrajectory_zero,Complex.ext_iff]

private theorem residual_coordinates {u : Triple} (root : residual (Real.pi/6) u=0) :
    rotatingTrajectory (seed u) (u 2) 1=0 ∧ rotatingTrajectory (seed u) (u 2) 3=0 ∧
    rotatingTrajectory (seed u) (u 2) 5=Real.pi/6 := by
  have v : 8*rotatingTrajectory (seed u) (u 2) 1=0 := congrFun root 0
  exact ⟨by linarith, congrFun root 1,sub_eq_zero.mp (show
    rotatingTrajectory (seed u) (u 2) 5-Real.pi/6=0 from congrFun root 2)⟩

theorem plotted_end {u : Triple} (root : residual (Real.pi/6) u=0) :
    plotted u (u 2)=((-rotatingP (seed u) (u 2):ℝ):ℂ)*
      Complex.exp (((Real.pi/6:ℝ):ℂ)*Complex.I) := by
  obtain ⟨_,q,a⟩ := residual_coordinates root
  rw [plotted,position,q,a]
  rfl

theorem plotted_step {u : Triple} (root : residual (Real.pi/6) u=0) (s : ℝ) :
    plotted u (s+2*u 2)=Complex.exp (((2*(Real.pi/6):ℝ):ℂ)*Complex.I)*plotted u s := by
  obtain ⟨v,q,a⟩:=residual_coordinates root
  let x:=rotatingTrajectory (seed u)
  have hb : x (u 2) 4=0 := rotatingTrajectory_parameter_constant (seed u) (u 2)
  have he : x (u 2)=x (-(u 2))+angleVector (2*(Real.pi/6)) := by
    rw [show x (-(u 2))=flip (x (u 2)) from symmetric_trajectory (u 1) (u 0) (u 2)]
    change x (u 2) 1=0 at v
    change x (u 2) 3=0 at q
    change x (u 2) 5=Real.pi/6 at a
    ext i;fin_cases i <;> simp [angleVector,flip,hb,v,q,a]
    ring
  dsimp only [plotted]
  rw [rotatingTrajectory_quasiperiodic he s]
  simp [position,angleVector,show (2:Fin 6)≠5 by decide,
    show (3:Fin 6)≠5 by decide,add_mul,Complex.exp_add]
  ring

end ClosedSimilarity.AxisReturn.Sixfold.Geometry
#print axioms ClosedSimilarity.AxisReturn.Sixfold.Geometry.plotted_step
#print axioms ClosedSimilarity.AxisReturn.Sixfold.Geometry.plotted_reflect
