import SolitonClassification.Mirror.MatchOrientation

/-! # Any similarity matches the normalized stress and oriented sign at one of the two marks -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Mirror
open Reflection SlowStress

open ShapeMoments.Shooting

theorem move_stress {p q : Profile} {j : Bool} {s r : ℝ} (u : r≠0)
    (k : ∀ t, q.c.k t=r*(ShapeMoments.Shooting.sign j*p.c.k (s+r*t))) (t : ℝ) :
    relativeStress q t=relativeStress p (s+r*t) := by
  rw [relativeStress,relativeStress,Images.scale k u,Images.stress k,
    mul_div_mul_left _ _ (pow_ne_zero _ u)]

theorem Wind.stress_period {p : Journey} {σ : ℝ} {N M d : ℕ} (w : Wind σ N M d p) :
    Function.Periodic (relativeStress w.actual) p.length := by
  intro t
  rw [relativeStress,relativeStress,Radius.stress,Radius.stress]
  change √((p.k (t+p.length)^2/2)^2+p.v (t+p.length)^2)/_=
    √((p.k t^2/2)^2+p.v t^2)/_
  rw [p.k_step,p.v_step]

def Match (q z : Profile) (σ τ t : ℝ) :=
  relativeStress z 0=relativeStress q t ∧ 0<τ*σ*q.c.k t

theorem match_marks {p q : Journey} {σ τ : ℝ} {N M d : ℕ}
    (w : Wind σ N M d p) (z : Wind τ N M d q) (b : p.Primitive)
    (e : Related (range w.actual.X) (range z.actual.X)) :
    Match w.actual z.actual σ τ 0 ∨ Match w.actual z.actual σ τ (p.length/2) := by
  obtain ⟨j,s,r,u,k⟩ := (Images.rates _ _).mp e
  have h : Rates p q s r (ShapeMoments.Shooting.sign j) := k
  have v := h.positive w z u (ShapeMoments.Shooting.sign_ne _) b
  have x := move_stress u k 0
  rw [mul_zero,add_zero] at x
  rcases (centers p b).mp (h.center u (ShapeMoments.Shooting.sign_ne _)) with
    ⟨m,rfl⟩|⟨m,rfl⟩
  · left
    rw [←zero_add ((m:ℝ)*p.length),w.stress_period.int_mul m] at x
    rw [←zero_add ((m:ℝ)*p.length),p.k_step.int_mul m] at v
    exact ⟨x,v⟩
  right
  rw [w.stress_period.int_mul m] at x
  rw [p.k_step.int_mul m] at v
  exact ⟨x,v⟩

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.match_marks
