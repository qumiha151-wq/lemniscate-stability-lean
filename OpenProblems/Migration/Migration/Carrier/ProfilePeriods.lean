import Migration.Carrier.SmoothError
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! # Periodicity of the slow jets and of the full state in its two independent spatial phases -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Modulation
variable {Y : ℝ → ℝ → ℂ} {J : Set ℝ} {δ e : ℝ}

def Cyclic (Y : ℝ → ℝ → ℂ) := ∀ t, Function.Periodic (Y t) (2*π)

theorem derivative_period {f : ℝ → ℂ} (h : Function.Periodic f (2*π)) :
    Function.Periodic (deriv f) (2*π) := by
  intro x
  rw [← deriv_comp_add_const,show (fun u => f (u+2*π)) = f from funext h]

theorem Cyclic.spatial (h : Cyclic Y) : Cyclic (da Y) :=
  fun t => derivative_period (h t)

theorem Cyclic.temporal (h : Cyclic Y) : Cyclic (dt Y) := by
  intro t a
  unfold dt
  rw [show (fun s => Y s (a+2*π)) = fun s => Y s a from funext (fun s => h s a)]

theorem sample_fast (Y : ℝ → ℝ → ℂ) (e t a : ℝ) :
    Function.Periodic (fun x => sample Y (e,x,t,a)) (2*π) := by
  intro x
  simp only [sample,state,scheme,data,row₀,row₁,row₂,row₃,timeTail,P_period x,Q_period x,
    shape_period x,derivative_period shape_period x,derivative_period (derivative_period shape_period) x,
    derivative_period (derivative_period (derivative_period shape_period)) x]

theorem Cyclic.sample_slow (h : Cyclic Y) (e x t : ℝ) :
    Function.Periodic (fun a => sample Y (e,x,t,a)) (2*π) := by
  intro a
  have b := h.spatial.spatial.spatial
  have v := b t
  simp only [sample,state,scheme,data,row₀,row₁,row₂,row₃,timeTail,h.spatial t a,
    h.spatial.spatial t a,v a,derivative_period v a,derivative_period (derivative_period v) a,
    derivative_period (derivative_period (derivative_period v)) a,
    h.spatial.temporal t a,h.spatial.spatial.temporal t a]

end Modulation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Modulation.Cyclic.spatial
#print axioms MigrationGeometry.Carrier.Modulation.Cyclic.temporal
#print axioms MigrationGeometry.Carrier.Modulation.sample_fast
#print axioms MigrationGeometry.Carrier.Modulation.Cyclic.sample_slow
