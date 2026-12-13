import LengthGrowth.ActualFlow.ArcPrimitives
import LengthGrowth.ActualFlow.ArcParam

/-! A scalar conservation law determines the time derivative of
the primitive anchored at a point where the flux vanishes. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Quarter Matching
open Edge Corrector

variable {a T : ℝ} {n : ℕ} {i j k m : Bool} {f g : ℝ → ℝ → ℝ}

variable {W : ℝ → Fin 5 → ℝ → ℝ} {Q : ℝ → ℝ → ℝ} {R ω : ℝ} {l : ℝ → ℝ}

variable {t z : ℝ}

def ArcLocal (f : ℝ → ℝ → ℝ) :=
  ∀ ⦃a T : ℝ⦄, 0 < a → a ≤ T →
    ContinuousOn (Function.uncurry f) (Icc a T ×ˢ Icc (0:ℝ) 1)

theorem arc_balance {x : ℝ} {v : ℝ → ℝ}
    (hf : Continuous (Function.uncurry f)) (hg : ArcLocal g)
    (hd : ∀ r, 0 < r → ∀ y ∈ Icc (0:ℝ) 1, HasDerivAt (fun u => f u y) (g r y) r)
    (ht : 0 < t) (hv : ∀ y ∈ Icc (0:ℝ) 1,
      HasDerivWithinAt v (g t y) (Icc 0 1) y)
    (hx : x ∈ Icc (0:ℝ) 1) (he : v x = 0) (hz : z ∈ Icc (0:ℝ) 1) :
    HasDerivAt (fun r => ∫ y in x..z, f r y) (v z) t := by
  have ha : 0 < t/2 := by positivity
  have hu : t ∈ Ioo (t/2) (t+1) := ⟨by linarith,by linarith⟩
  have hc := hg ha (hu.1.trans hu.2).le
  have hk : ContinuousOn (g t) (Icc (0:ℝ) 1) :=
    hc.comp ((continuous_const (y := t)).prodMk continuous_id).continuousOn
      (fun _ hy => ⟨Ioo_subset_Icc_self hu,hy⟩)
  refine (arc_param hf.continuousOn hc (fun r hr => hd r (ha.trans hr.1))
    hu hx hz).congr_deriv ?_
  rcases le_total x z with h|h
  · rw [arc_ftc hx hz h hv hk,he,sub_zero]
  · rw [intervalIntegral.integral_symm,arc_ftc hz hx h hv hk,he,zero_sub,neg_neg]

def arcSpeed (l : ℝ → ℝ) (W : ℝ → Fin 5 → ℝ → ℝ) (t : ℝ) :=
  -fixedDrift (l t) (W t) 1

namespace UnitFlow

variable (h : UnitFlow R ω l W Q)
include h

theorem arcSpeed_cont : Continuous (arcSpeed l W) :=
  (h.drift_cont.comp (continuous_id'.prodMk (continuous_const (y := (1:ℝ))))).neg

theorem arcSpeed_law (ht : 0 < t) : HasDerivAt l (arcSpeed l W t) t := h.law t ht

end UnitFlow

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.arc_balance
