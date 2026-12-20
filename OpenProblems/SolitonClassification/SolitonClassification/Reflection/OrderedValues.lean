import SolitonClassification.Reflection.FourPerCount

/-! # A first-period criterion from two ordered level sets of one scalar observable -/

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

def OrderedValues (f : ℝ → ℝ) (L : ℝ) :=
  ∀ x y, 0≤x → x≤y → y≤L/2 → f x=f (L/2) → f y≠f 0

namespace OrderedValues
variable {f : ℝ → ℝ} {L : ℝ} (h : OrderedValues f L)
include h

theorem no_short {a : ℝ} (i : 0<a) (p : Function.Periodic f a) : L/2<a := by
  by_contra! k
  obtain ⟨n,b,_⟩ := existsUnique_add_zsmul_mem_Ico i (L/2) 0
  rw [zero_add] at b
  have e : f a=f 0 := by simpa only [zero_add] using p 0
  exact h _ a b.1 b.2.le k (p.zsmul n _) e

theorem least (q : Function.Periodic f L) {a : ℝ} (i : 0<a) (p : Function.Periodic f a) :
    L≤a := by
  by_contra! k
  have c := h.no_short i p
  have v := h.no_short (sub_pos.mpr k) (q.sub_period p)
  linarith

theorem multiple (b : 0<L) (q : Function.Periodic f L) {a : ℝ} (i : 0<a)
    (p : Function.Periodic f a) : ∃ n : ℕ, 1≤n ∧ a=n*L := by
  obtain ⟨m,g,_⟩ := existsUnique_sub_zsmul_mem_Ico b a 0
  rw [zero_add] at g
  have e : a=m • L := by
    rcases g.1.eq_or_lt with k|k
    · exact sub_eq_zero.mp k.symm
    exact (g.2.not_ge (h.least q k (p.sub_period (q.zsmul m)))).elim
  rw [zsmul_eq_mul] at e
  have t : 0<(m:ℝ) := pos_of_mul_pos_left (e ▸ i) b.le
  have u : 0<m := by exact_mod_cast t
  refine ⟨m.toNat,by omega,?_⟩
  rw [←Int.cast_natCast,Int.toNat_of_nonneg u.le,e]

end OrderedValues

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.OrderedValues.multiple
