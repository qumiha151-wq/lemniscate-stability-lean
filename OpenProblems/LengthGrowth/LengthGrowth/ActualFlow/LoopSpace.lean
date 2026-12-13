import LengthGrowth.ActualFlow.LoopCell

/-! Spatial derivatives of the reflected frame, including the joints.
The period of the real angle gives turning number zero. -/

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

theorem loop_primitive {u v : ℝ → ℝ} (hv : ContDiff ℝ ∞ v)
    (hd : ∀ z, HasDerivAt u (v z) z) : ContDiff ℝ ∞ u := by
  have he : deriv u = v := funext fun z => (hd z).deriv
  exact contDiff_infty_iff_deriv.mpr ⟨fun z => (hd z).differentiableAt,he.symm ▸ hv⟩

namespace UnitFlow

variable (h : UnitFlow R ω₀ l W Q)
include h

theorem loopK_smooth (ht : 0 < t) : ContDiff ℝ ∞ (loopK W t) :=
  (arcReflect_of_strip (fun n => (h.strip_all ht le_rfl n).1)
    (show t ∈ Icc t t from ⟨le_rfl,le_rfl⟩)).1

theorem loopTheta_z (ht : 0 < t) (z : ℝ) :
    HasDerivAt (loopTheta l W t) (l t * loopK W t z) z := by
  have hd := arcMirror_deriv (n := 1) (g := fun y => l t * W t 0 y)
    (fun y _ => (h.arcTheta_z t y).hasDerivWithinAt) (by simp)
    (fun _ => arcTheta_one l W t) (fun _ => by rw [(h.mode_ends ht.le).1,mul_zero])
    (by simp) z
  apply hd.congr_deriv
  obtain ⟨x,s,d,c⟩ := loop_cell z
  rw [loopK,arcReflect,c.mirror,c.mirror]
  rcases c.direction with rfl|rfl <;> ring

theorem loopX_z (ht : 0 < t) (z : ℝ) :
    HasDerivAt (loopX l W t) (l t * Real.cos (loopTheta l W t z)) z := by
  have hd := arcFold_deriv (n := 1) (g := fun y => l t * Real.cos (arcTheta l W t y))
    (fun y _ => (h.arcX_z t y).hasDerivWithinAt) (by simp [arcX])
    (fun _ => h.arc_closed ht.le) (by simp) (by simp) z
  apply hd.congr_deriv
  obtain ⟨x,s,d,c⟩ := loop_cell z
  rw [c.fold,c.cos]
  rcases c.direction with rfl|rfl <;> ring

theorem loopY_z (_ht : 0 < t) (z : ℝ) :
    HasDerivAt (loopY l W t) (l t * Real.sin (loopTheta l W t z)) z := by
  have hd := arcMirror_deriv (n := 0) (g := fun y => l t * Real.sin (arcTheta l W t y))
    (fun y _ => (h.arcY_z t y).hasDerivWithinAt) (by simp [arcY])
    (by simp) (by simp) (by simp [arcTheta_one]) z
  apply hd.congr_deriv
  obtain ⟨x,s,d,c⟩ := loop_cell z
  rw [c.mirror,c.sin]
  ring

theorem loopTheta_smooth (ht : 0 < t) : ContDiff ℝ ∞ (loopTheta l W t) :=
  loop_primitive (contDiff_const.mul (h.loopK_smooth ht)) (h.loopTheta_z ht)

theorem loopX_smooth (ht : 0 < t) : ContDiff ℝ ∞ (loopX l W t) :=
  loop_primitive (contDiff_const.mul (h.loopTheta_smooth ht).cos) (h.loopX_z ht)

theorem loopY_smooth (ht : 0 < t) : ContDiff ℝ ∞ (loopY l W t) :=
  loop_primitive (contDiff_const.mul (h.loopTheta_smooth ht).sin) (h.loopY_z ht)

end UnitFlow

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.UnitFlow.loopX_smooth
#print axioms LengthGrowth.RotatingFront.Rows.Join.UnitFlow.loopY_smooth
