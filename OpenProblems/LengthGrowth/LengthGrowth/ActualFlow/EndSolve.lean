import LengthGrowth.ActualFlow.EndTail
import LengthGrowth.ActualFlow.EndVolterra
import LengthGrowth.ActualFlow.EndStability

/-! Solve for the length as a functional of the curvature perturbation.
The solution is stable in total variation, including at infinite time. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Quarter Matching


def lengthVelocity (a : Profile) (R : ℝ) (u : ℝ → ℝ → ℝ) (b : ℝ → ℝ) (t : ℝ) :=
  lengthRate a (lengthAt R a.w t) (b t) (u t)

def lengthDist (a : Profile) (R : ℝ) (u v w z : ℝ → ℝ → ℝ) (t : ℝ) :=
  endDist (lengthAt R a.w t) (u t) (v t) (w t) (z t)

structure LengthLaw (a : Profile) (R : ℝ) (u : ℝ → ℝ → ℝ) (b : ℝ → ℝ) : Prop where
  cont : Continuous b
  small : ∀ t, |b t| ≤ 1/2
  integral : ∀ t : ℝ, b t = ∫ s in (0:ℝ)..(max t 0), lengthVelocity a R u b s

structure LengthData (a : Profile) (R D : ℝ) (u v : ℝ → ℝ → ℝ) : Prop where
  slices : ∀ᵐ t ∂half, EndSlice (lengthAt R a.w t) (u t) (v t)
  valid : Integrable (lengthInput a R u v) half
  cost : (∫ t, lengthInput a R u v t ∂half) ≤ 1/(8*D)
  meas : ∀ b : ℝ → ℝ, Continuous b → (∀ t, |b t| ≤ 1/2) →
    AEStronglyMeasurable (lengthVelocity a R u b) half

variable {a : Profile} {R D : ℝ} {u v w z : ℝ → ℝ → ℝ} {b c : ℝ → ℝ}

theorem LengthLaw.start (h : LengthLaw a R u b) : b 0 = 0 := by
  simpa only [max_self,intervalIntegral.integral_same] using h.integral 0

theorem EndReady.solve (H : EndReady a R D) (h : LengthData a R D u v) :
    ∃ b, LengthLaw a R u b := by
  obtain ⟨hi,hb⟩ := H.bound h.valid h.cost
  obtain ⟨b,hc,hs,he⟩ := end_volterra
    (f := fun t r => lengthRate a (lengthAt R a.w t) r (u t))
    hi hi hb (by linarith)
    (h.slices.mono fun t ht => H.control.zero (H.long t) ht)
    (h.slices.mono fun t ht _ _ ha hc => H.control.lip (H.long t) ha hc ht) h.meas
  exact ⟨b,hc,hs,he⟩

theorem LengthLaw.velocity (hb : LengthLaw a R u b) (H : EndReady a R D)
    (h : LengthData a R D u v) :
    Integrable (lengthVelocity a R u b) half ∧
      (∫ t, |lengthVelocity a R u b t| ∂half) ≤
      3/2 * ∫ t, lengthBound a R D u v t ∂half := by
  have hi := (H.bound h.valid h.cost).1.const_mul (3/2)
  have hd : ∀ᵐ t ∂half, |lengthVelocity a R u b t| ≤ 3/2 * lengthBound a R D u v t := by
    filter_upwards [h.slices] with t ht
    have hu := H.control.zero (H.long t) ht
    have hv := H.control.lip (H.long t) (hb.small t) (by norm_num : |(0:ℝ)| ≤ 1/2) ht
    rw [sub_zero] at hv
    have hj := hv.trans (mul_le_mul_of_nonneg_left (hb.small t)
      (endBudget_nonneg a H.control.pos _ _ _))
    have hm := abs_add_le (lengthVelocity a R u b t - lengthRate a (lengthAt R a.w t) 0 (u t))
      (lengthRate a (lengthAt R a.w t) 0 (u t))
    rw [sub_add_cancel] at hm
    unfold lengthBound lengthVelocity at *
    linarith
  have hv : Integrable (lengthVelocity a R u b) half := hi.mono'
    (h.meas b hb.cont hb.small) (by simpa only [Real.norm_eq_abs] using hd)
  exact ⟨hv,(integral_mono_ae hv.abs hi hd).trans_eq (integral_const_mul _ _)⟩

theorem LengthLaw.stable (hb : LengthLaw a R u b) (hc : LengthLaw a R w c)
    (H : EndReady a R D) (h : LengthData a R D u v) (j : LengthData a R D w z)
    (hd : Integrable (lengthDist a R u v w z) half) :
    (∫ t, |lengthVelocity a R u b t - lengthVelocity a R w c t| ∂half) ≤
      2*D * ∫ t, lengthDist a R u v w z t ∂half := by
  obtain ⟨hi,hs⟩ := H.bound j.valid j.cost
  have he := end_variation (hb.velocity H h).1 (hc.velocity H j).1 (hd.const_mul D) hi
    (by linarith)
    ((h.slices.and j.slices).mono fun t ht =>
      H.control.mixed (H.long t) (hb.small t) (hc.small t) ht.1 ht.2)
    (Eventually.of_forall fun _ => endBudget_nonneg a H.control.pos _ _ _)
    hb.integral hc.integral
  rwa [integral_const_mul,← mul_assoc] at he

theorem EndReady.unique (H : EndReady a R D) (h : LengthData a R D u v) :
    ∃! b, LengthLaw a R u b := by
  obtain ⟨b,hb⟩ := H.solve h
  refine ⟨b,hb,fun c hc => ?_⟩
  have hd : lengthDist a R u v u v = 0 := by
    funext t
    simp [lengthDist,endDist,endNorm_zero]
  have hv := hc.stable hb H h h (by rw [hd]; exact integrable_zero _ _ _)
  rw [hd] at hv
  simp only [Pi.zero_apply,integral_zero,mul_zero] at hv
  funext t
  exact sub_eq_zero.mp (abs_nonpos_iff.mp ((end_primitive_dist (hc.velocity H h).1
    (hb.velocity H h).1 hc.integral hb.integral t).trans hv))


end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.LengthLaw.stable
#print axioms LengthGrowth.RotatingFront.Rows.Join.EndReady.unique
