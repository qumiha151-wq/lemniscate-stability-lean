import SolitonClassification.Mirror.CommonLifts

/-! # The geometric and oscillator windings on a prescribed closed lap -/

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

structure Wind (σ : ℝ) (N M d : ℕ) (p : Journey) : Prop where
  sign : Sign σ
  winding : 0<N
  copies : 0<d
  cycles : M=p.j*d
  turn : d*p.turn=σ*N*(2*π)
  prime : Nat.Coprime N M

variable {σ : ℝ} {N M d : ℕ} {p : Journey} (h : Wind σ N M d p)
include h

theorem Wind.count : 0<M := h.cycles.symm ▸ Nat.mul_pos p.count h.copies

theorem Wind.closes : spin (d*p.turn)=1 := by
  rw [h.turn]
  apply spin_integral.mpr
  rcases h.sign with rfl|rfl
  · exact ⟨(N:ℤ),by simp⟩
  exact ⟨-(N:ℤ),by simp⟩

theorem Wind.increments : Advances p.phaseAt (d*p.length) (M*cycle) ∧
    Advances p.headingAt (d*p.length) (σ*N*(2*π)) := by
  constructor
  · intro s
    rw [repeat_angle p.phaseAt_step d,h.cycles,Nat.cast_mul];ring
  intro s
  rw [repeat_angle p.heading_step d,h.turn]

theorem Wind.primitive {a : ℝ} (i : 0<a) (k : Function.Periodic p.curve a) :
    ∃ l : ℕ, 0<l ∧ a=l*(d*p.length) := by
  have v := p.tangent_return k
  obtain ⟨r,t,u⟩ := phase_return p i (p.curvature_return v)
  obtain ⟨z,j⟩ := spin_shift (a:=a) p.headingAt_c
    (fun t => by rw [←p.tangent_eq,←p.tangent_eq,v])
  obtain ⟨s,y⟩ := compare_increments p.phaseAt_mono h.increments.1 u h.increments.2 j
  obtain ⟨l,e,_,w⟩ := coprime_ratio h.sign h.count t h.prime s y
  exact ⟨l,e,w⟩

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.Wind.closes
#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.Wind.primitive
