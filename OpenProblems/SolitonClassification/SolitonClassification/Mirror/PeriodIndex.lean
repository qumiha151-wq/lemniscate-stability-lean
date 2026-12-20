import SolitonClassification.Mirror.LeastCurvature

/-! # The geometric period is an integer multiple of the least support period -/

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

structure IndexOf (p : Profile) (L : ℝ) (d : ℕ) : Prop where
  least : IsLeast (Times p) L
  pos : 0<d
  total : p.c.period=d*L

theorem multiples_of_least {p : Profile} {L s : ℝ} (h : IsLeast (Times p) L)
    (v : s∈Times p) : ∃ j : ℕ, 0<j ∧ s=j*L := by
  obtain ⟨m,y,_⟩ := existsUnique_sub_zsmul_mem_Ico h.1.1 s 0
  rw [zero_add] at y
  have e : s=m • L := by
    rcases y.1.eq_or_lt with k|k
    · exact sub_eq_zero.mp k.symm
    exact (y.2.not_ge (h.2 ⟨k,v.2.sub_period (h.1.2.zsmul m)⟩)).elim
  rw [zsmul_eq_mul] at e
  have m₀ : (0:ℝ)<m := pos_of_mul_pos_left (e ▸ v.1) h.1.1.le
  have b : 0<m := by exact_mod_cast m₀
  exact ⟨m.toNat,by omega,by rw [←Int.cast_natCast,Int.toNat_of_nonneg b.le,e]⟩

theorem index_exists (p : Profile) : ∃ L d, IndexOf p L d := by
  obtain ⟨L,h⟩ := least_exists p
  obtain ⟨d,i,k⟩ := multiples_of_least h ⟨p.c.period_pos,p.c.periodic_k⟩
  exact ⟨L,d,h,i,k⟩

theorem IndexOf.physical {p : Profile} {L : ℝ} {d : ℕ} (h : IndexOf p L d) :
    p.SupportLap (L/p.A) ∧ ∀ u, p.SupportLap u → L/p.A≤u := by
  constructor
  · rw [support_iff p (div_pos h.least.1.1 p.Ap),mul_div_cancel₀ _ p.Ap.ne']
    exact h.least.1.2
  intro u v
  rw [div_le_iff₀ p.Ap,mul_comm]
  exact h.least.2 ⟨mul_pos p.Ap v.positive,v.k⟩

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.index_exists
#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.IndexOf.physical
