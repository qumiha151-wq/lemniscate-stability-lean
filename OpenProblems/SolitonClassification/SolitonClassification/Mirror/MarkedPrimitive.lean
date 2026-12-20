import SolitonClassification.Mirror.StressShifts

/-! # Coprime quarter and phase counts force the least curvature period -/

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

theorem multiple_of_samples {n : ℕ} {a ε : ℝ} (b : Axis a)
    (u : ∀ x∈band, ε≤|1-stripe a x|) (p : Journey)
    (f : ∀ s : ℝ, |p.arc.w s-stripe a (n*s)|<ε) (h : Nat.Coprime n p.j) :
    p.Primitive := by
  intro t i k
  obtain ⟨r,d,y,e⟩ := fixed_samples p i k
  have v (m : ℕ) : |1-stripe a (m*(n*(2*r/p.j)))|<ε := by
    rw [mul_left_comm (m:ℝ) n,←e m]
    exact f _
  obtain ⟨z,w⟩ := rotation_escape b u v
  obtain ⟨l,j⟩ := forced_divisor p h w
  refine ⟨l,Nat.pos_of_ne_zero (fun t => d.ne' (by rw [j,t,mul_zero])),
    p.phaseAt_mono.injective ?_⟩
  have g := y 0
  have m := repeat_angle p.phaseAt_step l 0
  rw [zero_add,j,Nat.cast_mul] at g
  rw [zero_add] at m
  rw [g,m];ring

theorem Run.primitive {σ a : ℝ} {n : ℕ} {P : ℕ → Journey} (h : Run σ a n P) :
    ∀ᶠ j in atTop, Nat.Coprime n j → (P j).Primitive := by
  obtain ⟨ε,i,u⟩ := h.axis.isolation
  filter_upwards [h.width_close i,h.index] with j f b c
  exact multiple_of_samples h.axis u _ f (by rw [b];exact c)

theorem Grid.primitive {σ a : ℝ} {N : ℕ} {U V : ℕ → Journey} (g : Grid σ a N U V) :
    ∀ᶠ M in atTop, Nat.Coprime N M → (combine U V M).Primitive := by
  filter_upwards [oscillations_large.eventually g.odd.primitive,
    oscillations_large.eventually g.even.primitive] with M b c d
  have e := (parity d).2.2.1
  unfold combine
  unfold quarters at e
  split
  · rename_i t;rw [if_pos t] at e;exact c e
  rename_i t;rw [if_neg t] at e;exact b e

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.multiple_of_samples
#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.Run.primitive
#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.Grid.primitive
