import SolitonClassification.Endpoint.Profiles

/-! # Multiplicity one and the centered gap -/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
open Real
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Endpoint

open BernoulliGeometry

theorem deriv_period {f : ℝ → ℝ} {p : ℝ} (h : Function.Periodic f p) :
    Function.Periodic (deriv f) p := by
  intro s
  rw [←deriv_comp_add_const,show (fun x => f (x+p))=f from funext h]

theorem curvature_period {C : ClosedUnitFrenetCurve} {p : ℝ}
    (h : Function.Periodic (position C) p) : Function.Periodic C.positionCurvature p := by
  have a : Function.Periodic C.x p := by
    intro s
    simpa [position] using congrArg Complex.re (h s)
  have b : Function.Periodic C.y p := by
    intro s
    simpa [position] using congrArg Complex.im (h s)
  intro s
  rw [ClosedUnitFrenetCurve.positionCurvature,ClosedUnitFrenetCurve.positionCurvature,
    deriv_period a,deriv_period b,deriv_period (deriv_period a),deriv_period (deriv_period b)]

theorem beta_period : Function.Periodic beta (2*π) := by
  intro s
  simp only [beta,height,phase,root,cos_add_two_pi,sin_add_two_pi]

theorem clock_period {C : ClosedUnitFrenetCurve} {s₀ d : ℝ} {R : ℂ} (p : 0 < d)
    (h : ∀ u, position C (s₀+d*arc u) = position C s₀+(d:ℂ)*R*beta u) :
    Function.Periodic C.positionCurvature (d*arc (2*π)) := by
  apply curvature_period
  intro s
  obtain ⟨u,t⟩ := arc_surjective ((s-s₀)/d)
  have e : s₀+d*arc u=s := by rw [t,mul_div_cancel₀ _ p.ne'];ring
  have j : s₀+d*arc (u+2*π)=s+d*arc (2*π) := by rw [arc_period]; linarith
  rw [←j,←e,h,h,beta_period]

end ClosedSimilarity.Endpoint

namespace ClosedSimilarity.Endpoint

open BernoulliGeometry

/-- Equality to a once-traversed Bernoulli lemniscate in arclength
coordinates, including scale and center. -/
def Once (C : ClosedUnitFrenetCurve) (d₀ x y : ℝ) : Prop :=
  ∃ (s₀ d : ℝ) (R : ℂ),0 < d ∧ ‖R‖=1 ∧ d₀*d^4=15/2 ∧ C.x s₀=x ∧ C.y s₀=y ∧
    C.period=d*arc (2*π) ∧
    ∀ u, position C (s₀+d*arc u)=position C s₀+(d:ℂ)*R*beta u

theorem once_of_minimum {C : ClosedUnitFrenetCurve} {d₀ x y : ℝ}
    (h : 0 < d₀) (c : IsBernoulliCover C d₀ (-d₀*x) (-d₀*y))
    (min : ∀ {t : ℝ},0 < t → Function.Periodic C.positionCurvature t → C.period ≤ t) :
    Once C d₀ x y := by
  obtain ⟨s,d,R,m,dp,r,mp,b,xs,ys,u,eq⟩ := c
  have p : 0 < arc (2*π) := by
    simpa only [arc_zero] using arc_strictMono (show 0 < 2*π by positivity)
  refine ⟨s,d,R,dp,r,b,mul_left_cancel₀ h.ne' (by linarith only [xs]),
    mul_left_cancel₀ h.ne' (by linarith only [ys]),?_,eq⟩
  apply le_antisymm (min (mul_pos dp p) (clock_period dp eq))
  rw [u]
  exact mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left p.le (show (1:ℝ) ≤ m by exact_mod_cast mp)) dp.le

end ClosedSimilarity.Endpoint

namespace ClosedSimilarity.Endpoint

open BernoulliGeometry
namespace Law
variable {C : ClosedUnitFrenetCurve} {d₀ x y l r : ℝ}
variable (h : Law C d₀ x y)

theorem once_of_return (w : Return h.orbit l (l+C.period/2)) :
    (∫ s in (0:ℝ)..C.period,|C.positionCurvature s|)=3*π ∧
    0 < d₀ ∧ Once C d₀ x y := by
  obtain ⟨p,c⟩ := h.identify w
  refine ⟨?_,p,once_of_minimum p c ?_⟩
  · rw [←h.curvature,h.orbit.half_absolute_turn w.kl w.pl w.ql,w.absolute_turn]
    ring
  intro t tp per
  have b := w.no_subperiod t tp (by rwa [h.curvature])
  linarith

include h
/-- An absolute-curvature condition instead of an energy condition. -/
theorem once_of_total_turn (g : Hit C x y l)
    (turn : Window ((∫ s in (0:ℝ)..C.period,|C.positionCurvature s|)/2)) :
    (∫ s in (0:ℝ)..C.period,|C.positionCurvature s|)=3*π ∧
    0 < d₀ ∧ Once C d₀ x y := by
  obtain ⟨kl,pl,ql⟩ := h.marker g
  obtain ⟨kr,pr,qr⟩ := h.orbit.centered_half_marker kl pl ql
  rw [←h.curvature,h.orbit.half_absolute_turn kl pl ql,mul_div_cancel_left₀ _
    (two_pos : (0:ℝ)<2).ne'] at turn
  exact h.once_of_return ⟨C.period_pos,by linarith [C.period_pos],kl,kr,pl,pr,ql,qr,turn⟩

end Law

end ClosedSimilarity.Endpoint

namespace ClosedSimilarity.Endpoint

/-- The centered case of the low-bending alternative. No assumption of
embeddedness, turning number, multiplicity or additional reflection is used. -/
theorem centered_once (C : ClosedUnitFrenetCurve) {d₀ x y l : ℝ}
    (shape : ∀ s,C.positionForce s = -d₀*(-(C.x s-x)*C.ty s+(C.y s-y)*C.tx s))
    (kl : C.positionCurvature l=0) (xl : C.x l=x) (yl : C.y l=y)
    (energy : C.period*(∫ s in (0:ℝ)..C.period,C.positionCurvature s^2) ≤ 36*π) :
    (∫ s in (0:ℝ)..C.period,|C.positionCurvature s|)=3*π ∧
    0 < d₀ ∧ Once C d₀ x y := by
  have h : Law C d₀ x y := shape
  exact h.once_of_return (h.low_return ⟨kl,xl,yl⟩ energy)

theorem centered_gap (C : ClosedUnitFrenetCurve) {d₀ x y l : ℝ}
    (shape : Law C d₀ x y) (hit : Hit C x y l) (other : ¬Once C d₀ x y) :
    36*π < C.period*(∫ s in (0:ℝ)..C.period,C.positionCurvature s^2) ∧
    ¬Window ((∫ s in (0:ℝ)..C.period,|C.positionCurvature s|)/2) := by
  refine ⟨lt_of_not_ge (fun e => other ?_),fun w => other (shape.once_of_total_turn hit w).2.2⟩
  exact (shape.once_of_return (shape.low_return hit e)).2.2

end ClosedSimilarity.Endpoint

#print axioms ClosedSimilarity.Endpoint.curvature_period
#print axioms ClosedSimilarity.Endpoint.clock_period
#print axioms ClosedSimilarity.Endpoint.once_of_minimum
#print axioms ClosedSimilarity.Endpoint.Law.once_of_return
#print axioms ClosedSimilarity.Endpoint.Law.once_of_total_turn
#print axioms ClosedSimilarity.Endpoint.centered_once
#print axioms ClosedSimilarity.Endpoint.centered_gap
