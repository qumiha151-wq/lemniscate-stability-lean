import SolitonClassification.Endpoint.Scaling

/-! # Global identification from a single return -/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
open Real
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Endpoint

/-- Pure similarity equation centered at a prescribed point. -/
def Law (C : ClosedUnitFrenetCurve) (d₀ x y : ℝ) : Prop :=
  ∀ s, C.positionForce s = -d₀*(-(C.x s-x)*C.ty s+(C.y s-y)*C.tx s)

/-- A visit to the center at zero curvature. -/
def Hit (C : ClosedUnitFrenetCurve) (x y s : ℝ) : Prop :=
  C.positionCurvature s=0 ∧ C.x s=x ∧ C.y s=y

namespace Law
variable {C : ClosedUnitFrenetCurve} {d₀ x y l r s : ℝ}
variable (h : Law C d₀ x y)

def orbit : PeriodicSupportProfile d₀ 0 C.period :=
  (C.lowBendingRecenter x y).centeredSupportProfile (by
    intro t
    have e : (C.lowBendingRecenter x y).positionForce = C.positionForce := by
      rw [ClosedUnitFrenetCurve.positionForce_eq,C.positionForce_eq]; rfl
    rw [e,zero_mul,sub_zero]
    exact h t)

theorem curvature : h.orbit.k=C.positionCurvature := C.positionCurvature_eq.symm

theorem marker (g : Hit C x y s) : h.orbit.k s=0 ∧ h.orbit.p s=0 ∧ h.orbit.q s=0 := by
  refine ⟨by rw [h.curvature,g.1],?_,?_⟩
  · change -(C.x s-x)*C.ty s+(C.y s-y)*C.tx s=0
    simp [g.2.1,g.2.2]
  change (C.x s-x)*C.tx s+(C.y s-y)*C.ty s=0
  simp [g.2.1,g.2.2]

include h
theorem law (s : ℝ) : C.positionForce s =
    -d₀*C.normalSupport s+(-d₀*x)*C.ty s-(-d₀*y)*C.tx s := by
  rw [h]
  unfold ClosedUnitFrenetCurve.normalSupport
  ring

end Law

end ClosedSimilarity.Endpoint

namespace ClosedSimilarity.Endpoint

open BernoulliGeometry
namespace Law
variable {C : ClosedUnitFrenetCurve} {d₀ x y l r : ℝ}
variable (h : Law C d₀ x y)

theorem short_return (lr : l < r) (g : Hit C x y l) (j : Hit C x y r)
    (turn : Window (∫ s in l..r,|C.positionCurvature s|)) :
    Return h.orbit l r := by
  obtain ⟨kl,pl,ql⟩ := h.marker g
  obtain ⟨kr,pr,qr⟩ := h.marker j
  exact ⟨C.period_pos,lr,kl,kr,pl,pr,ql,qr,by rwa [h.curvature]⟩

theorem low_return (g : Hit C x y l)
    (energy : C.period*(∫ s in (0:ℝ)..C.period,C.positionCurvature s^2) ≤ 36*π) :
    Return h.orbit l (l+C.period/2) := by
  obtain ⟨kl,pl,ql⟩ := h.marker g
  exact Return.low C.period_pos kl pl ql (by rwa [h.curvature])

theorem identify (w : Return h.orbit l r) :
    0 < d₀ ∧ IsBernoulliCover C d₀ (-d₀*x) (-d₀*y) := by
  have e (s : ℝ) : C.positionForce s=h.orbit.force s := by rw [h]; simp [orbit,
    PeriodicSupportProfile.force,ClosedUnitFrenetCurve.centeredSupportProfile,
    ClosedUnitFrenetCurve.lowBendingRecenter,ClosedUnitFrenetCurve.normalSupport]
  apply C.bernoulli_of_exact_turn h.law w.lr
  · rw [←h.curvature,w.kl]
  · rw [←h.curvature,w.kr]
  · simp [e,PeriodicSupportProfile.force,w.pl]
  · simp [e,PeriodicSupportProfile.force,w.pr]
  rw [←h.curvature]
  exact w.exact_turn

end Law

end ClosedSimilarity.Endpoint

namespace ClosedSimilarity.Endpoint

open BernoulliGeometry
namespace Law
variable {C : ClosedUnitFrenetCurve} {d₀ x y l r : ℝ}
variable (h : Law C d₀ x y)

include h

/-- No a priori bound on length, energy, or covering multiplicity.
Only the total absolute curvature between the two visits is restricted. -/
theorem bernoulli_of_window (lr : l < r) (g : Hit C x y l) (j : Hit C x y r)
    (turn : Window (∫ s in l..r,|C.positionCurvature s|)) :
    (∫ s in l..r,|C.positionCurvature s|)=3*π/2 ∧
    0 < d₀ ∧ IsBernoulliCover C d₀ (-d₀*x) (-d₀*y) := by
  have q := h.short_return lr g j turn
  exact ⟨by rw [←h.curvature];exact q.absolute_turn,h.identify q⟩

theorem period_minimum (g : Hit C x y l)
    (energy : C.period*(∫ s in (0:ℝ)..C.period,C.positionCurvature s^2) ≤ 36*π)
    {u : ℝ} (p : 0 < u) (per : Function.Periodic C.positionCurvature u) :
    C.period ≤ u := by
  have q := (h.low_return g energy).no_subperiod u p (by rwa [h.curvature])
  linarith

end Law

end ClosedSimilarity.Endpoint

#print axioms ClosedSimilarity.Endpoint.Law.marker
#print axioms ClosedSimilarity.Endpoint.Law.law
#print axioms ClosedSimilarity.Endpoint.Law.short_return
#print axioms ClosedSimilarity.Endpoint.Law.low_return
#print axioms ClosedSimilarity.Endpoint.Law.identify
#print axioms ClosedSimilarity.Endpoint.Law.bernoulli_of_window
#print axioms ClosedSimilarity.Endpoint.Law.period_minimum
