import LengthGrowth.ActualFlow.EndActual
import LengthGrowth.ActualFlow.EndDistance
import LengthGrowth.ActualFlow.EndMap

/-! The length can be eliminated before solving the curvature equation.
The selection depends only on the prescribed curvature, independently
of the derivative representative, radius and time weight. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Quarter Matching


variable {a : Profile} {R D η P Q : ℝ} {u v w z : ℝ → ℝ → ℝ}

open Classical in
def lengthOffset (a : Profile) (R : ℝ) (u : ℝ → ℝ → ℝ) : ℝ → ℝ :=
  if h : ∃ b, LengthLaw a R u b then h.choose else 0

def selectedRate (a : Profile) (R : ℝ) (u : ℝ → ℝ → ℝ) :=
  lengthVelocity a R u (lengthOffset a R u)

theorem EndReady.select (H : EndReady a R D) (h : LengthData a R D u v) :
    LengthLaw a R u (lengthOffset a R u) ∧
      ∀ b, LengthLaw a R u b → b = lengthOffset a R u := by
  obtain he := H.solve h
  rw [lengthOffset,dif_pos he]
  exact ⟨he.choose_spec, fun _ hb => (H.unique h).unique hb he.choose_spec⟩

theorem EndPath.select (h : EndPath a R η P u v) (H : EndReady a R D) (hη : 0 < η)
    (hP : 0 ≤ P) (hp : Real.sqrt R * P ≤ endRadius D a.w η) :
    LengthLaw a R u (lengthOffset a R u) := (H.select (h.data H hη hP hp)).1

theorem EndPath.primitive (h : EndPath a R η P u v) (j : EndPath a R η Q w z)
    (H : EndReady a R D) (hη : 0 < η) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hp : Real.sqrt R * P ≤ endRadius D a.w η) (hq : Real.sqrt R * Q ≤ endRadius D a.w η) :
    (∀ t, |lengthOffset a R u t - lengthOffset a R w t| ≤
      ∫ s, |selectedRate a R u s - selectedRate a R w s| ∂half) ∧
    (∫ s, |selectedRate a R u s - selectedRate a R w s| ∂half) ≤
      2*D * ∫ t, lengthDist a R u v w z t ∂half := by
  have hu := h.data H hη hP hp
  have hw := j.data H hη hQ hq
  have hb := (H.select hu).1
  have hc := (H.select hw).1
  have hi := endDist_integrable (length_cont R a.w).measurable H.long
    h.meas h.derivMeas j.meas j.derivMeas h.slices j.slices hu.valid hw.valid
  exact ⟨end_primitive_dist (hb.velocity H hu).1 (hc.velocity H hw).1 hb.integral hc.integral,
    hb.stable hc H hu hw hi⟩

theorem EndPath.lipschitz (h : EndPath a R η P u v) (j : EndPath a R η Q w z)
    (H : EndReady a R D) (hη : 0 < η) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hp : Real.sqrt R * P ≤ endRadius D a.w η) (hq : Real.sqrt R * Q ≤ endRadius D a.w η)
    {E : ℝ} (he : 0 ≤ E)
    (hd : ∀ᵐ t ∂half, endNorm (lengthAt R a.w t) (u t-w t) +
      endNorm (lengthAt R a.w t) (v t-z t) ≤ E * Real.exp (-η*t)) :
    (∫ t, |selectedRate a R u t - selectedRate a R w t| ∂half) ≤
      2*D * (endCost a.w η * Real.sqrt R * E) ∧
    ∀ t, |lengthOffset a R u t - lengthOffset a R w t| ≤
      2*D * (endCost a.w η * Real.sqrt R * E) := by
  obtain ⟨hl,hr⟩ := h.primitive j H hη hP hQ hp hq
  have ht := (h.distance j H hη hP hQ hp hq he hd).2
  have hD := H.control.pos
  have hb := hr.trans (mul_le_mul_of_nonneg_left ht (by positivity))
  exact ⟨hb,fun t => (hl t).trans hb⟩


end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.EndReady.select
#print axioms LengthGrowth.RotatingFront.Rows.Join.EndPath.primitive
#print axioms LengthGrowth.RotatingFront.Rows.Join.EndPath.lipschitz
