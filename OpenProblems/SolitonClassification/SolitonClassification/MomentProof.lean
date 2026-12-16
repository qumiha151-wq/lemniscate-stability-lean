import SolitonClassification.MomentSize

noncomputable section
open Set Filter MvPolynomial
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} {R : ℚ} {S : Set (Poly ι)}

/-- A finite proof in the rational polynomial ring. Products of
unrelated input constraints are not required. -/
inductive Cert (R : ℚ) (S : Set (Poly ι)) : Poly ι → Prop
  | number (q : ℚ) : 0≤q → Cert R S (C q)
  | test {p} : p∈S → Cert R S p
  | square (p) : Cert R S (p*p)
  | add {p q} : Cert R S p → Cert R S q → Cert R S (p+q)
  | scale {p} (t : ℚ) : 0≤t → Cert R S p → Cert R S (C t*p)
  | plus {p} (i : ι) : Cert R S p → Cert R S (p*(C R+X i))
  | minus {p} (i : ι) : Cert R S p → Cert R S (p*(C R-X i))

namespace Cert
variable {p q m : Poly ι}

theorem sound {x : ι → ℝ} (c : Cert R S p) (h : Feasible R S x) :
    0≤value x p := by
  induction c with
  | number r hr => rw [value_C]; exact Rat.cast_nonneg.mpr hr
  | test ht => exact h.2 _ ht
  | square p => rw [value_mul]; exact mul_self_nonneg _
  | add _ _ a b => rw [map_add]; exact add_nonneg a b
  | scale t ht _ b =>
    rw [value_mul,value_C]
    exact mul_nonneg (Rat.cast_nonneg.mpr ht) b
  | plus i _ a =>
    rw [value_mul,map_add,value_C,value_X]
    exact mul_nonneg a (by linarith [(abs_le.mp (h.1 i)).1])
  | minus i _ a =>
    rw [value_mul,map_sub,value_C,value_X]
    exact mul_nonneg a (sub_nonneg.mpr (abs_le.mp (h.1 i)).2)

theorem mask (hm : Mask R m) (c : Cert R S p) : Cert R S (m*p) := by
  induction hm with
  | unit => rwa [one_mul]
  | plus i h a =>
    rw [mul_right_comm]
    exact a.plus i
  | minus i h a =>
    rw [mul_right_comm]
    exact a.minus i

theorem average (a : Cert R S p) (b : Cert R S q) : Cert R S (C (1/2:ℚ)*(p+q)) :=
  .scale _ (by norm_num) (a.add b)

theorem bound {A : ℚ} (h : Size R p A) :
    Cert R S (C A + p) ∧ Cert R S (C A - p) := by
  induction h with
  | number r =>
    rw [←map_add,←map_sub]
    exact ⟨.number _ (by linarith [neg_le_abs r]),
      .number _ (sub_nonneg.mpr (le_abs_self r))⟩
  | add p q a b =>
    rw [map_add,add_add_add_comm,add_sub_add_comm]
    exact ⟨a.1.add b.1,a.2.add b.2⟩
  | @mul p A i _ a =>
    have h2 : C (1/2:ℚ) * (2 : Poly ι) = 1 := by
      have v : (2 : Poly ι) = C (2:ℚ) := by
        rw [show (2:ℚ)=1+1 by norm_num,map_add,map_one,one_add_one_eq_two]
      rw [v,←map_mul,show (1/2:ℚ)*2=1 by norm_num,map_one]
    constructor
    · convert average (a.1.plus i) (a.2.minus i) using 1
      rw [map_mul]
      linear_combination -(C R * C A + p * X i) * h2
    · convert average (a.1.minus i) (a.2.plus i) using 1
      rw [map_mul]
      linear_combination -(C R * C A - p * X i) * h2

end Cert

end ClosedSimilarity.ShapeMoments
#print axioms ClosedSimilarity.ShapeMoments.Cert.sound
#print axioms ClosedSimilarity.ShapeMoments.Cert.mask
#print axioms ClosedSimilarity.ShapeMoments.Cert.bound
