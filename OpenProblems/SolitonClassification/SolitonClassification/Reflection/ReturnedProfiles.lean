import SolitonClassification.Reflection.RationalClosure

/-! # Geometric conclusions for each constructed closed profile -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Reflection
open SlowStress

structure Returned (p : Profile) (j m n : ℕ) : Prop where
  pure : p.a=1 ∧ p.b=0
  angle : (∫ s in (0:ℝ)..p.c.period, p.c.k s)=m*(2*π)
  simple : ∀ s, p.c.k s=0 → p.c.v s≠0
  zeros : ∀ s, (Ico s (s+p.c.period) ∩ {x | p.c.k x=0}).Finite ∧
    (Ico s (s+p.c.period) ∩ {x | p.c.k x=0}).ncard=2*j*n
  counts : ∀ s, (Ico s (s+p.c.period) ∩ crossings p.c.k).ncard=2*j*n
  support : ∃ L, p.SupportLap L ∧ p.c.period=n*(p.A*L) ∧
    RationalTurn (p.totalTurn L) m n ∧ (p.zerosOn 0 L (crossings p.c.k)).ncard=2*j

theorem Journey.returned (p : Journey) {m n : ℕ} (h : RationalTurn p.turn m n) :
    Returned (p.realize h) p.j m n := by
  refine ⟨⟨rfl,rfl⟩,p.real_turn h,p.simple,p.zeros h,p.inflections h,
    p.length/(p.realize h).A,p.support_period _ _,?_,?_,?_⟩
  · rw [mul_div_cancel₀ _ (p.realize h).Ap.ne'];rfl
  · rw [realize,p.lap_turn];exact h
  rw [Profile.zerosOn,Profile.arcAt,Profile.arcAt,mul_zero,add_zero,
    mul_div_cancel₀ _ (p.realize h).Ap.ne']
  simpa only [Nat.cast_one,one_mul,mul_one] using! p.regular_crossings 1 (p.realize h).o

theorem Sequence.high {a : ℝ} {P : ℕ → Journey} (v : Sequence a P) (B : ℝ) :
    ∀ᶠ j in atTop, ∀ {m n : ℕ} (h : RationalTurn (P j).turn m n),
      B<((P j).realize h).H ∧ Returned ((P j).realize h) j m n := by
  have t := (tendsto_pow_atTop (α:=ℝ) (by decide : (2:ℕ)≠0)).comp v.large
  filter_upwards [t.eventually (eventually_gt_atTop B),v.index] with j w e m n h
  have b := (P j).returned h
  rw [e] at b
  exact ⟨lt_of_lt_of_le w ((P j).stress_lower h),b⟩

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Journey.returned
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Sequence.high
