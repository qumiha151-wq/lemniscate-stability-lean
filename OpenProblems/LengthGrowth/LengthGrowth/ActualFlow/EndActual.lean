import LengthGrowth.ActualFlow.EndSolve
import LengthGrowth.ActualFlow.EndDerivative

/-! Restore the physical endpoint law for a prescribed perturbation.
The next-order term in the normalized length has a finite limit. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Quarter Matching


variable {a : Profile} {R D : ℝ} {u v : ℝ → ℝ → ℝ} {b : ℝ → ℝ}

def actualQuarter (a : Profile) (R : ℝ) (b : ℝ → ℝ) (t : ℝ) :=
  lengthAt R a.w t + b t

theorem LengthLaw.actual (hb : LengthLaw a R u b) (H : EndReady a R D)
    (h : LengthData a R D u v) :
    actualQuarter a R b 0 = R ∧
    (∀ t, 1 ≤ actualQuarter a R b t) ∧
    (∀ T, AbsolutelyContinuousOnInterval b 0 T) ∧
    (∀ᵐ t ∂half, HasDerivAt b (lengthVelocity a R u b t) t ∧
      HasDerivAt (actualQuarter a R b)
        (-G (restore a (lengthAt R a.w t) (b t) (u t)) (actualQuarter a R b t)) t) ∧
    Tendsto (fun t => actualQuarter a R b t - a.w*t) atTop
      (𝓝 (R + ∫ s, lengthVelocity a R u b s ∂half)) := by
  have hi := (hb.velocity H h).1
  refine ⟨?_,?_,end_absolute hi hb.integral,?_,?_⟩
  · simp [actualQuarter,lengthAt,hb.start]
  · intro t
    unfold actualQuarter
    linarith [H.long t,(abs_le.mp (hb.small t)).1]
  · filter_upwards [half_pos,end_derivative hi hb.integral] with t ht hd
    have hl : HasDerivAt (lengthAt R a.w) a.w t := by
      have hh := (((hasDerivAt_id' t).const_mul a.w).const_add R)
      rw [mul_one] at hh
      refine hh.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds ht] with s hs
      simp only [lengthAt,max_eq_left (le_of_lt (show 0 < s from hs))]
    refine ⟨hd,(hl.add hd).congr_deriv ?_⟩
    unfold lengthVelocity lengthRate driftEnd actualQuarter
    ring
  · refine ((end_tendsto hi hb.integral).const_add R).congr' ?_
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    rw [actualQuarter,lengthAt,max_eq_left ht]
    ring

theorem LengthLaw.variation (hb : LengthLaw a R u b) (H : EndReady a R D)
    (h : LengthData a R D u v) :
    (∫ t, |lengthVelocity a R u b t| ∂half) ≤ 3/8 ∧ ∀ t : ℝ, |b t| ≤ 3/8 := by
  obtain ⟨hi,hb'⟩ := hb.velocity H h
  have h₁ : (∫ t, |lengthVelocity a R u b t| ∂half) ≤ 3/8 := by
    linarith [(H.bound h.valid h.cost).2]
  refine ⟨h₁,fun t => ?_⟩
  have h₀ : ∀ t : ℝ, (0:ℝ) = ∫ _ in (0:ℝ)..(max t 0), (0:ℝ) := by simp
  have hm := end_primitive_dist hi (integrable_zero _ _ _) hb.integral
    (c := fun _ => 0) h₀ t
  simp only [Pi.zero_apply,sub_zero] at hm
  exact hm.trans h₁


end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.LengthLaw.actual
#print axioms LengthGrowth.RotatingFront.Rows.Join.LengthLaw.variation
