import SolitonClassification.Remainders.ProjectedForce

/-! # Corrected equations on an interval with a linear stress floor -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Remainders

section
open Exponential Excess
variable {e s t x y b a κ δ M R X L ε A B C K c u v r : ℝ} {p : Circuit} {z : Motion}
variable {φ : ℝ → ℝ} {F G : ℝ → ℂ}
variable {d : Face}
open Complex (I)
variable {U V W Z : ℂ}
variable {n : ℕ}

structure Fitted (d : Face) (δ C L X : ℝ) : Prop extends Regulated d δ C where
  left : 0≤L
  right : X≤π/2
  span : L<X
  live : ∀ x∈Icc L X, δ≤d.r x
  lower : ∀ x∈Icc L X, (x+δ)/16≤d.r x

theorem Regulated.pos (h : Regulated d δ C) : 0<δ := h.scale ▸ d.pos
theorem Regulated.small (h : Regulated d δ C) : δ≤1 := h.scale ▸ d.cap
theorem Regulated.cp (h : Regulated d δ C) : 0<C := zero_lt_one.trans_le h.large

structure Proxy (d : Face) (L X δ B : ℝ) (F G : ℝ → ℂ) : Prop where
  u : ∀ x∈Icc L X, ‖F x-d.U x‖≤B/(x+δ)
  v : ∀ x∈Icc L X, ‖G x-d.V x‖≤B/(x+δ)^2
  speed : ∀ x∈Icc L X, ∃ f g, HasDerivAt F f x ∧ HasDerivAt G g x ∧
    ‖f-G x‖≤B/(x+δ)^2 ∧ ‖g+F x+(d.force x-d.U x)‖≤B/(x+δ)^3

namespace Fitted
variable (h : Fitted d δ C L X)
include h

theorem range (j : x∈Icc L X) : x∈Icc 0 (π/2) :=
  ⟨h.left.trans j.1,j.2.trans h.right⟩

theorem width (j : x∈Icc L X) : 0<x+δ ∧ x+δ≤3 :=
  ⟨add_pos_of_nonneg_of_pos (h.range j).1 h.pos,
    by linarith only [(h.range j).2,h.small,pi_lt_four]⟩

theorem inverse (j : x∈Icc L X) (m : n≤3) (k : M*pulse d≤C*δ^3) :
    M*pulse d/d.r x^n≤4096*C*δ^3/(x+δ)^n := by
  have a := (h.width j).1
  have b := h.pos.trans_le (h.live x j)
  have t : x+δ≤16*d.r x := by linarith only [h.lower x j]
  have w := pow_le_pow_left₀ a.le t n
  rw [mul_pow] at w
  have e : (16:ℝ)^n≤4096 := (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤16) m).trans (by norm_num)
  have r := w.trans (mul_le_mul_of_nonneg_right e (pow_nonneg b.le n))
  rw [div_le_div_iff₀ (pow_pos b n) (pow_pos a n)]
  linarith only [mul_le_mul_of_nonneg_right k (pow_pos a n).le,
    mul_le_mul_of_nonneg_left r (mul_pos h.cp (pow_pos h.pos 3)).le]
end Fitted

end

/-! ## An integrated comparison with separate error orders -/

section
open Exponential Excess
variable {e s t x y b a κ δ M R X L ε A B C K c u v r : ℝ} {p : Circuit} {z : Motion}
variable {φ : ℝ → ℝ} {F G : ℝ → ℂ}
variable {d : Face}
open Complex (I)
variable {U V W Z : ℂ}
variable {n : ℕ}
namespace Fitted
variable (h : Fitted d δ C L X)
include h

theorem proxy : ∃ F G, Proxy d L X δ (8192*C*δ^3) F G := by
  have a : ∀ x∈Icc L X, d.κ≤d.r x := by rw [h.scale];exact h.live
  obtain ⟨φ,l⟩ := face_lift h.span a
  obtain ⟨M,m,k⟩ := h.accuracy
  have u (x) (j : x∈Icc L X) := m.costs h.limited l j
  have b (x) (j : x∈Icc L X) :
      ‖d.CU φ x‖≤4096*C*δ^3/(x+δ) := by
    have e := h.inverse j (by decide : 1≤3) k
    rw [pow_one,pow_one] at e
    exact (u _ j).cu.trans e
  have c (x) (j : x∈Icc L X) :=
    (u _ j).cv.trans (h.inverse j (by decide : 2≤3) k)
  have r := h.cp
  have s := h.pos
  refine ⟨fun x => d.U x-d.CU φ x,fun x => d.V x-d.CV φ x,?_,?_,?_⟩
  · intro x j
    rw [sub_right_comm,sub_self,zero_sub,norm_neg]
    exact (b x j).trans (by have := (h.width j).1;gcongr;norm_num)
  · intro x j
    rw [sub_right_comm,sub_self,zero_sub,norm_neg]
    exact (c x j).trans (by gcongr;norm_num)
  intro x j
  refine ⟨_,_,l.adjusted_U j,l.adjusted_V j,?_,?_⟩
  · rw [show d.V x-d.RU φ x-(d.V x-d.CV φ x)=d.CV φ x-d.RU φ x by abel]
    apply (norm_sub_le ..).trans
    have r := (u _ j).ru.trans (h.inverse j (by decide : 2≤3) k)
    exact (add_le_add (c x j) r).trans_eq (by rw [←add_div];ring)
  rw [show -d.force x-d.RV φ x+(d.U x-d.CU φ x)+(d.force x-d.U x)=
    -(d.RV φ x+d.CU φ x) by abel,norm_neg]
  apply (norm_add_le ..).trans
  have v := h.pos.trans_le (h.live _ j)
  have w := (u _ j).rv.trans (h.inverse j (by decide : 3≤3) k)
  have y : ‖d.CU φ x‖≤M*pulse d/d.r x^3 := by
    have e := zero_lt_one.trans_le m.large
    exact (u _ j).cu.trans (div_le_div_of_nonneg_left
      (mul_pos e (pulse_pos d)).le (pow_pos v 3) (pow_le_of_le_one v.le (d.r_le x) (by decide)))
  exact (add_le_add w (y.trans (h.inverse j (by decide : 3≤3) k))).trans_eq
    (by rw [←add_div];ring)
end Fitted

end

end Remainders

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Remainders.Fitted.inverse
#print axioms ClosedSimilarity.Limits.Remainders.Fitted.proxy
