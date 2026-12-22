import Migration.Carrier.PhaseLinear.PlanePair

/-! # Smooth families of real linear plane maps in complex Fourier coordinates -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace PhaseLinear

open Frequency Evolution Macro MovingFrame
variable {a b d t x ε : ℝ} {Y : ℝ → ℝ → ℂ}

def component (F : Factor) (i : Bool) : Factor := if i then
    ⟨fun p => ↑(F.fn p).im,⟨Complex.ofRealCLM.contDiff.comp
      (Complex.imCLM.contDiff.comp F.reg.smooth),fun t x => by rw [F.reg.period]⟩⟩
  else
    ⟨fun p => ↑(F.fn p).re,⟨Complex.ofRealCLM.contDiff.comp
      (Complex.reCLM.contDiff.comp F.reg.smooth),fun t x => by rw [F.reg.period]⟩⟩

theorem component_apply (F : Factor) (t x : ℝ) (i : Bool) :
    (component F i).atTime t x = pair (F.atTime t x) i := by
  cases i <;> rfl

structure Plane where
  fn : ℝ × ℝ → ℂ → ℂ
  linear : ∀ p, IsLinearMap ℝ (fn p)
  smooth : ∀ z, SmoothFamily (fun p => fn p z)

namespace Plane
variable (H : Plane)

def mat : Mat := fun i j => component ⟨fun p => H.fn p (axis j),H.smooth _⟩ i

theorem apply (t x : ℝ) (z : ℂ) :
    act H.mat t x (pair z) = pair (H.fn (t,x) z) := by
  funext i
  simp only [act,mat,component_apply]
  rw [pair_expansion (H.linear (t,x)) z i]
  rfl

theorem inverse (K : Plane) (t x : ℝ)
    (e : ∀ z, H.fn (t,x) (K.fn (t,x) z) = z) (v : Vec) :
    act H.mat t x (act K.mat t x v) = v := by
  let M := compose H.mat K.mat
  have k (i j : Bool) : (M i j).atTime t x = pair (axis j) i := by
    unfold M
    rw [← act_axis,act_compose,K.apply,H.apply,e]
  rw [← act_compose]
  change act M t x v = _
  funext i
  rw [act,k,k]
  cases i <;> simp [pair,axis]

end Plane

end PhaseLinear

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.PhaseLinear.Plane.apply
#print axioms MigrationGeometry.Carrier.PhaseLinear.Plane.inverse
