import LengthGrowth.ActualFlow.RealPlaneBlock
import LengthGrowth.ActualFlow.ShortProfile

/-! The terminal assembly for the 64-segment route needs no spectral input.
The remaining hypothesis is the finite-interval family of solutions. -/
noncomputable section
open Real Set MeasureTheory
namespace LengthGrowth.RotatingFront.RealPlanes

open Tail Short Matching

namespace Root
variable {o a : ℝ} (H : Root o a)
include H

theorem stable_wave (x : V4) (t : ℝ) :
    ‖H.model.incl (H.model.wave t (H.model.sProj x))‖ ≤ 3*exp (-a*t)*‖x‖ := by
  rw [H.stable_coords]
  obtain ⟨hh,hv,_,hb,hc,hc',hs⟩ := H.parameters (Or.inr rfl)
  obtain ⟨hk,hp⟩ := H.small_coords (Or.inr rfl) x
  exact oscillator H.model _ hh hv hb hc hc' hs hk hp t

theorem unstable_wave (x : V4) (t : ℝ) :
    ‖H.model.opposite.incl (H.model.opposite.wave t (H.model.uProj x))‖ ≤
      3*exp (a*t)*‖x‖ := by
  rw [H.unstable_coords]
  obtain ⟨hh,hv,_,hb,hc,hc',hs⟩ := H.parameters (Or.inl rfl)
  obtain ⟨hk,hp⟩ := H.small_coords (Or.inl rfl) x
  have hi : -H.model.opposite.a = a := neg_neg a
  have app := @oscillator H.model.opposite (coords o a x) ‖x‖
  rw [hi] at app
  exact app hh hv hb hc hc' hs hk hp t

/-- A full real exponential-group bound, useful on the later finite segments. -/
theorem forward (x : V4) {t : ℝ} (ht : 0 ≤ t) :
    ‖H.model.flow t x‖ ≤ 6*exp (a*t)*‖x‖ := by
  rw [Block.flow_app]
  have hp : 0 ≤ a := by linarith only [H.range.1]
  have ha : exp (-a*t) ≤ exp (a*t) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_self hp) ht)
  refine (norm_add_le _ _).trans ((add_le_add (H.stable_wave x t) (H.unstable_wave x t)).trans ?_)
  linarith only [mul_le_mul_of_nonneg_right ha (norm_nonneg x)]

theorem sharp : Short.Sharp (H.model.linearData H.speed) := by
  constructor
  · intro t ht x
    change ‖H.model.flow t (H.model.incl (H.model.sProj x))‖ ≤ _
    rw [Block.flow_stable]
    have hi : -a*t ≤ -17*t/60 := by nlinarith only [H.range.1,ht]
    exact (H.stable_wave x t).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (exp_le_exp.mpr hi) (by norm_num)) (norm_nonneg x))
  · intro t ht x
    change ‖H.model.flow (-t) (H.model.opposite.incl (H.model.uProj x))‖ ≤ _
    rw [H.model.flow_unstable H.speed]
    have hi : a*(-t) ≤ -t/4 := by nlinarith only [H.range.1,ht]
    exact (H.unstable_wave x (-t)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (exp_le_exp.mpr hi) (by norm_num)) (norm_nonneg x))
end Root

/-- From a finite arc to an exact solution on the real line with the
quantitative terminal decay. All spectral tests are internal to this proof. -/
theorem short_profile {m : Endpoint} (p : FiniteArc m) : Realized p := by
  obtain ⟨a,H⟩ := exists_root (o := seedW) (by norm_num [seedW])
  exact profile_of_sharp (a := a) (v := v seedW (-a)) p
    (by linarith only [H.range.1]) (by linarith only [H.range.2])
    H.eq (Root.left_v seedW a) H.sharp rfl (H.model.stable_of_zero H.speed)

end LengthGrowth.RotatingFront.RealPlanes

#print axioms LengthGrowth.RotatingFront.RealPlanes.short_profile
