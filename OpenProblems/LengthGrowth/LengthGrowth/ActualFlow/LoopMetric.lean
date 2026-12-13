import LengthGrowth.ActualFlow.LoopPhysical
import LengthGrowth.ActualFlow.LoopSpace

/-! A statement independent of the construction. The parameter has
period four, the signed curvature is dθ/ds, and ds = v(t) dz. The
periodic lift of the angle specifies zero turning. -/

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

def planeLength (x y : ℝ → ℝ) : ℝ :=
  ∫ z in (0:ℝ)..4, Real.sqrt ((deriv x z)^2 + (deriv y z)^2)

structure NormalLoop (X Y θ K A : ℝ → ℝ → ℝ) (v : ℝ → ℝ) : Prop where
  pos : ∀ t, 0 ≤ t → 0 < v t
  closed : ∀ t, 0 ≤ t → Function.Periodic (X t) 4 ∧ Function.Periodic (Y t) 4
  angle : ∀ t, 0 ≤ t → Function.Periodic (θ t) 4
  smooth : ∀ t, 0 ≤ t → ContDiff ℝ ∞ (X t) ∧ ContDiff ℝ ∞ (Y t) ∧
    ContDiff ℝ ∞ (θ t) ∧ ContDiff ℝ ∞ (K t)
  tangent : ∀ t, 0 ≤ t → ∀ z, HasDerivAt (X t) (v t * Real.cos (θ t z)) z ∧
    HasDerivAt (Y t) (v t * Real.sin (θ t z)) z
  curvature : ∀ t, 0 ≤ t → ∀ z, HasDerivAt (θ t) (v t * K t z) z
  rate : ∀ t, 0 ≤ t → ∀ z,
    HasDerivAt (fun r => X r z)
      (elasticTerm (v t) (K t) z * Real.sin (θ t z) + A t z * Real.cos (θ t z)) t ∧
    HasDerivAt (fun r => Y r z)
      (-elasticTerm (v t) (K t) z * Real.cos (θ t z) + A t z * Real.sin (θ t z)) t

namespace NormalLoop
variable {X Y θ K A : ℝ → ℝ → ℝ} {v : ℝ → ℝ} (h : NormalLoop X Y θ K A v)
include h

theorem speed (ht : 0 ≤ t) (z : ℝ) :
    Real.sqrt ((deriv (X t) z)^2 + (deriv (Y t) z)^2) = v t := by
  obtain ⟨hx,hy⟩ := h.tangent t ht z
  rw [hx.deriv,hy.deriv,mul_pow,mul_pow,← mul_add,Real.cos_sq_add_sin_sq,mul_one,
      Real.sqrt_sq (h.pos t ht).le]

theorem length (ht : 0 ≤ t) : planeLength (X t) (Y t) = 4*v t := by
  unfold planeLength
  simp_rw [h.speed ht]
  simp [intervalIntegral.integral_const]

theorem normal_rate (ht : 0 ≤ t) (z : ℝ) :
    -Real.sin (θ t z) * deriv (fun r => X r z) t +
     Real.cos (θ t z) * deriv (fun r => Y r z) t = -elasticTerm (v t) (K t) z := by
  obtain ⟨hx,hy⟩ := h.rate t ht z
  rw [hx.deriv,hy.deriv]
  linear_combination -elasticTerm (v t) (K t) z * Real.sin_sq_add_cos_sq (θ t z)

end NormalLoop

namespace UnitFlow

variable (h : UnitFlow R ω₀ l W Q)
include h

theorem physical :
    NormalLoop (physX l W) (physY l W) (physTheta l W) (physK W) (physA l W) (physSpeed l) := by
  constructor
  · intro t _
    exact mul_pos (loopScale_pos t) (zero_lt_one.trans_le (h.lower _))
  · intro t _
    exact ⟨fun z => congrArg (loopScale t * ·) (arcFold_periodic 1 (arcX l W (loopClock t)) z),
      fun z => congrArg (loopScale t * ·) (arcMirror_periodic 0 (arcY l W (loopClock t)) z)⟩
  · exact fun t _ => arcMirror_periodic 1 (arcTheta l W (loopClock t))
  · intro t ht
    have hs := loopClock_pos ht
    exact ⟨contDiff_const.mul (h.loopX_smooth hs),contDiff_const.mul (h.loopY_smooth hs),
      h.loopTheta_smooth hs,contDiff_const.mul (h.loopK_smooth hs)⟩
  · intro t ht z
    constructor
    · apply ((h.loopX_z (loopClock_pos ht) z).const_mul (loopScale t)).congr_deriv
      exact (mul_assoc _ _ _).symm
    · apply ((h.loopY_z (loopClock_pos ht) z).const_mul (loopScale t)).congr_deriv
      exact (mul_assoc _ _ _).symm
  · intro t ht z
    apply (h.loopTheta_z (loopClock_pos ht) z).congr_deriv
    unfold physSpeed physK
    have hp := loopScale_pos t
    field_simp
  · exact fun _ ht z => ⟨h.physX_time ht z,h.physY_time ht z⟩

end UnitFlow

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.UnitFlow.physical
#print axioms LengthGrowth.RotatingFront.Rows.Join.NormalLoop.normal_rate
