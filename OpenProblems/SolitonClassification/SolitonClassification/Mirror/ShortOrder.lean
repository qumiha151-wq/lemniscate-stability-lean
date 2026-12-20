import SolitonClassification.Mirror.ShortMark

/-! # Each primitive single oscillation return has rotation order half the inflection count -/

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

theorem index_from_lap {p : Profile} {L : ℝ} {d : ℕ} (v : p.SupportLap L)
    (i : p.c.period=d*(p.A*L)) (k : ∀ u, p.SupportLap u → L≤u) :
    IndexOf p (p.A*L) d := by
  have a : 0<d := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero,zero_mul] at i
    exact p.c.period_pos.ne' i
  refine ⟨⟨⟨mul_pos p.Ap v.positive,v.k⟩,fun t e => ?_⟩,a,i⟩
  have w := k (t/p.A) ((support_iff p (div_pos e.1 p.Ap)).mpr
    (by rw [mul_div_cancel₀ _ p.Ap.ne'];exact e.2))
  rw [le_div_iff₀ p.Ap,mul_comm] at w
  exact w

theorem cycle_order {p : Profile} {M : ℕ} {z : ℤ} (b : RealCycle p M z) (v : z≠0) :
    (rotations p).ncard=M := by
  obtain ⟨_,u,e,k,_⟩ := b.support
  apply (index_from_lap u e k).order b.first
  rw [Profile.rotation,b.angle]
  exact mul_ne_zero (by exact_mod_cast v) (by positivity)

theorem cycle_nonzero {p : Profile} {M : ℕ} {N : ℕ} (b : RealCycle p M N) (i : 0<N) :
    p.rotation≠0 := by
  rw [Profile.rotation,b.angle,Int.cast_natCast]
  positivity

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.index_from_lap
#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.cycle_order
