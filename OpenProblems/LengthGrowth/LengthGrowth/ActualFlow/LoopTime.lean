import LengthGrowth.ActualFlow.LoopCell

/-! The signed reflection formulas transport the pointwise evolution
to all parameter values without differentiating an extension in time
at an interface that moves. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Quarter Matching
open Edge Corrector

variable {a T : ℝ} {n : ℕ} {i j k m : Bool} {f g : ℝ → ℝ → ℝ}

variable {W : ℝ → Fin 5 → ℝ → ℝ} {Q : ℝ → ℝ → ℝ} {R ω₀ : ℝ} {l : ℝ → ℝ}

variable {t z : ℝ}
open scoped ContDiff

def loopDX (l : ℝ → ℝ) (W : LoopData) (t z : ℝ) :=
  loopF l W t z * Real.sin (loopTheta l W t z) + loopA l W t z * Real.cos (loopTheta l W t z)
    - loopX l W t z / 2

def loopDY (l : ℝ → ℝ) (W : LoopData) (t z : ℝ) :=
  -loopF l W t z * Real.cos (loopTheta l W t z) + loopA l W t z * Real.sin (loopTheta l W t z)
    - loopY l W t z / 2

namespace UnitFlow

variable (h : UnitFlow R ω₀ l W Q)
include h

theorem loopX_time (ht : 0 < t) (z : ℝ) :
    HasDerivAt (fun r => loopX l W r z) (loopDX l W t z) t := by
  obtain ⟨x,s,d,c⟩ := loop_cell z
  have he (r : ℝ) : loopX l W r z = d * arcX l W r x := by rw [loopX,c.fold,pow_one]
  simp_rw [loopDX,he]
  apply ((h.arcX_time ht c.mem).const_mul d).congr_deriv
  rw [c.sin,c.cos,loopF,arcReflect,c.mirror,loopA,c.fold,arcDX]
  rcases c.sign with rfl|rfl <;> ring

theorem loopY_time (ht : 0 < t) (z : ℝ) :
    HasDerivAt (fun r => loopY l W r z) (loopDY l W t z) t := by
  obtain ⟨x,s,d,c⟩ := loop_cell z
  have he (r : ℝ) : loopY l W r z = s * arcY l W r x := by
    rw [loopY,c.mirror,pow_zero,one_mul]
  simp_rw [loopDY,he]
  apply ((h.arcY_time ht c.mem).const_mul s).congr_deriv
  rw [c.sin,c.cos,loopF,arcReflect,c.mirror,loopA,c.fold,arcDY]
  rcases c.direction with rfl|rfl <;> ring

theorem loop_force (ht : 0 < t) (z : ℝ) :
    loopF l W t z = ((l t)⁻¹)^2 * iteratedDeriv 2 (loopK W t) z + (loopK W t z)^3/2 := by
  have hj := (arcReflect_of_strip (fun n => (h.strip_all ht le_rfl n).1)
    (show t ∈ Icc t t from ⟨le_rfl,le_rfl⟩)).2 2
  obtain ⟨x,s,d,c⟩ := loop_cell z
  rw [loopK,hj,loopF,arcReflect,arcReflect,c.mirror,c.mirror,c.mirror,arcF]
  rcases c.direction with rfl|rfl <;> rcases c.sign with rfl|rfl <;> ring

end UnitFlow

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.UnitFlow.loop_force
#print axioms LengthGrowth.RotatingFront.Rows.Join.UnitFlow.loopX_time
