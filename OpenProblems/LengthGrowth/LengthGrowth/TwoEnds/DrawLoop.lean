import LengthGrowth.TwoEnds.PlaneImmersion

/-! # Closing the actual coordinate primitives and reconstructing the periodic immersion -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows LengthGrowth.RotatingFront.Rows.Join

open Real

variable {a : Profile} {M L R : ℝ} {n : ℤ} {k f g : ℝ → ℝ}

open LengthGrowth.Inflections

variable {X Y θ K : ℝ → ℝ} {r : ℝ}

def primitive (f : ℝ → ℝ) (x : ℝ) := ∫ y in (0:ℝ)..x, f y

theorem primitive_deriv (c : Continuous f) (x : ℝ) :
    HasDerivAt (primitive f) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable _ _)
    (c.stronglyMeasurableAtFilter _ _) c.continuousAt

theorem primitive_smooth (c : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (primitive f) := by
  rw [contDiff_infty_iff_deriv]
  have b := primitive_deriv c.continuous
  exact ⟨fun x => (b x).differentiableAt,by rwa [show deriv (primitive f) = f from
    funext fun x => (b x).deriv]⟩

theorem primitive_closed (c : Continuous f) (p : Function.Periodic f 4)
    (m : (∫ x in (0:ℝ)..4, f x) = 0) : Function.Periodic (primitive f) 4 :=
  fun x => sub_eq_zero.mp ((period_primitive c p 0 x).trans m)

theorem Matched.realization (e : Matched n M L k) (c : Continuous k)
    (p : 0 < M+L) (a : ContDiff ℝ ∞ (doubled M L k)) :
    ∃ X Y, PlaneLoop n (rate M L) X Y (azimuth M L k) (doubled M L k) := by
  let F := fun x => rate M L*cos (azimuth M L k x)
  let G := fun x => rate M L*sin (azimuth M L k x)
  have b := azimuth_smooth a
  have i : ContDiff ℝ ∞ F := contDiff_const.mul (contDiff_cos.comp b)
  have j : ContDiff ℝ ∞ G := contDiff_const.mul (contDiff_sin.comp b)
  have t := e.total_turn c a.continuous
  have h : Function.Periodic F 4 := fun x => by simp only [F,t,cos_add_int_mul_two_pi]
  have g : Function.Periodic G 4 := fun x => by simp only [G,t,sin_add_int_mul_two_pi]
  obtain ⟨v,w⟩ := e.mean_tangent c a.continuous
  refine ⟨primitive F,primitive G,by unfold rate; positivity,⟨primitive_closed i.continuous h v,
    primitive_closed j.continuous g w⟩,⟨primitive_smooth i,primitive_smooth j,b,a⟩,t,?_,
    azimuth_d a.continuous⟩
  exact fun x => ⟨primitive_deriv i.continuous x,primitive_deriv j.continuous x⟩

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.primitive_closed
#print axioms LengthGrowth.TwoEnds.Matched.realization
