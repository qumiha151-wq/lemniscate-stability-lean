import SolitonClassification.Ray.AngleFlux

/-! # A two-point bound for the lifted angle in arclength -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray
namespace Shot

variable (x : Shot)

theorem spend {a b d : ℝ} (β : ℝ) (ab : a ≤ b)
    (h : ∀ s ∈ Icc a b, |x.k s| ≤ 1/2)
    (v : ∀ s ∈ Icc a b, (d*s)^2 ≤ x.v s ^ 2) :
    x.flux β b + d^2*b^3/6 ≤ x.flux β a + d^2*a^3/6 := by
  apply falls (f := fun s => x.flux β s + d^2*s^3/6) ab
  intro s hs
  refine ⟨_,(x.dflux β s).add ((((hasDerivAt_id' s).pow 3).const_mul (d^2)).div_const 6),?_⟩
  simp only [Nat.cast_ofNat, Nat.reduceSub, mul_one]
  linarith only [loss_lower (h s hs) (x.v s) (x.θ s - β), v s hs,
    sq_nonneg (x.θ s - β)]

theorem angle_work {T M d : ℝ} (p : 0 ≤ T) (r : T ≤ M)
    (h : ∀ s ∈ Icc 0 M, |x.k s| ≤ 1/2)
    (v : ∀ s ∈ Icc 0 T, (d*s)^2 ≤ x.v s ^ 2) :
    x.θ M * x.bend 0 + d^2*T^3/6 ≤ x.k M * x.v M := by
  have a := x.spend (x.θ M) p (fun s hs => h s ⟨hs.1, hs.2.trans r⟩) v
  have b := x.spend (d := 0) (x.θ M) r (fun s hs => h s ⟨p.trans hs.1,hs.2⟩)
    (by intro s _; simpa using sq_nonneg (x.v s))
  have j : x.flux (x.θ M) M = -x.k M * x.v M := by simp [flux]
  have i : x.flux (x.θ M) 0 = -x.θ M * x.bend 0 := by simp [flux, x.v0, x.θ0, x.G0]
  linarith only [a,b,i,j]

end Shot

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Shot.angle_work
