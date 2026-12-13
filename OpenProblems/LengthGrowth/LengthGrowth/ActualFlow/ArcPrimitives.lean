import LengthGrowth.ActualFlow.StripOutcome

/-! The angle and position are ordinary primitives. No reflection is
needed to track the initial closure condition. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Quarter Matching
open Edge Corrector

variable {a T : ℝ} {n : ℕ} {i j k m : Bool} {f g : ℝ → ℝ → ℝ}

variable {W : ℝ → Fin 5 → ℝ → ℝ} {Q : ℝ → ℝ → ℝ} {R ω : ℝ} {l : ℝ → ℝ}

variable {t z : ℝ}

theorem arc_ftc {u v : ℝ → ℝ} {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1)
    (hy : y ∈ Icc (0:ℝ) 1) (hxy : x ≤ y)
    (hd : ∀ z ∈ Icc (0:ℝ) 1, HasDerivWithinAt u (v z) (Icc 0 1) z)
    (hc : ContinuousOn v (Icc (0:ℝ) 1)) :
    ∫ z in x..y, v z = u y - u x := by
  have hs : Icc x y ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc hx.1 hy.2
  have hu : ContinuousOn u (Icc (0:ℝ) 1) := fun r hr => (hd r hr).continuousWithinAt
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxy (hu.mono hs)
  · exact fun r hr => (hd r (hs (Ioo_subset_Icc_self hr))).hasDerivAt
      (Icc_mem_nhds (hx.1.trans_lt hr.1) (hr.2.trans_le hy.2))
  · exact (hc.mono (by rw [uIcc_of_le hxy]; exact hs)).intervalIntegrable

def arcTheta (l : ℝ → ℝ) (W : ℝ → Fin 5 → ℝ → ℝ) (t z : ℝ) :=
  ∫ y in (1:ℝ)..z, l t * W t 0 y

def arcX (l : ℝ → ℝ) (W : ℝ → Fin 5 → ℝ → ℝ) (t z : ℝ) :=
  ∫ y in (0:ℝ)..z, l t * Real.cos (arcTheta l W t y)

def arcY (l : ℝ → ℝ) (W : ℝ → Fin 5 → ℝ → ℝ) (t z : ℝ) :=
  ∫ y in (0:ℝ)..z, l t * Real.sin (arcTheta l W t y)

theorem arcTheta_one (l : ℝ → ℝ) (W : ℝ → Fin 5 → ℝ → ℝ) (t : ℝ) :
    arcTheta l W t 1 = 0 := by simp [arcTheta]

namespace UnitFlow

variable (h : UnitFlow R ω l W Q)
include h

theorem arc_density : Continuous (Function.uncurry (fun t z => l t * W t 0 z)) :=
  (h.length.comp continuous_fst).mul h.weak.c₀

theorem arcTheta_cont : Continuous (Function.uncurry (arcTheta l W)) :=
  intervalIntegral.continuous_parametric_primitive_of_continuous h.arc_density

theorem arc_cos : Continuous (Function.uncurry
    (fun t z => l t * Real.cos (arcTheta l W t z))) :=
  (h.length.comp continuous_fst).mul (Real.continuous_cos.comp h.arcTheta_cont)

theorem arc_sin : Continuous (Function.uncurry
    (fun t z => l t * Real.sin (arcTheta l W t z))) :=
  (h.length.comp continuous_fst).mul (Real.continuous_sin.comp h.arcTheta_cont)

theorem arcX_cont : Continuous (Function.uncurry (arcX l W)) := moving_integral h.arc_cos
theorem arcY_cont : Continuous (Function.uncurry (arcY l W)) := moving_integral h.arc_sin

theorem arcTheta_z (t z : ℝ) : HasDerivAt (arcTheta l W t) (l t * W t 0 z) z := by
  have hc := h.arc_density.uncurry_left t
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 1 z)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem arcX_z (t z : ℝ) : HasDerivAt (arcX l W t) (l t * Real.cos (arcTheta l W t z)) z := by
  have hc := h.arc_cos.uncurry_left t
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 z)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem arcY_z (t z : ℝ) : HasDerivAt (arcY l W t) (l t * Real.sin (arcTheta l W t z)) z := by
  have hc := h.arc_sin.uncurry_left t
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 z)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem arcX_start : arcX l W 0 1 = 0 := by
  simp only [arcX,arcTheta,intervalIntegral.integral_const_mul,h.start]
  have he (y : ℝ) : Real.cos (R * ∫ x in (1:ℝ)..y, W 0 0 x) =
      Real.cos (R * ∫ x in y..1, W 0 0 x) := by
    rw [intervalIntegral.integral_symm,← Real.cos_neg (R * ∫ x in y..1, W 0 0 x)]
    congr 1
    ring
  simp_rw [he]
  rw [h.position,mul_zero]

end UnitFlow

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.UnitFlow.arcX_start
