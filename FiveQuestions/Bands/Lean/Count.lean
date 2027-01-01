module

public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-! Farey gaps for the three endpoints and for the angle at the
energy minimum. All integers are verified here. The enclosures of
the geometric constants themselves come from the ODE verification. -/
public noncomputable section
namespace FiveQuestions.Count

def Clear (D l u N : ℕ) : Prop :=
  ∀ p q : ℕ, q ≤ N → p*D ≤ q*l ∨ q*u ≤ p*D

theorem inside_neighbours {a b c d D l u p q : ℕ}
    (h₁ : a*D ≤ b*l) (h₂ : d*u ≤ c*D)
    (h₃ : q*l < p*D) (h₄ : p*D < q*u) (hb : 0 < b) (hd : 0 < d) :
    a*q < b*p ∧ d*p < c*q := by
  constructor
  · apply lt_of_mul_lt_mul_right _ (Nat.zero_le D)
    have ht := Nat.mul_lt_mul_of_pos_left h₃ hb
    nlinarith only [ht, Nat.mul_le_mul_left q h₁]
  · apply lt_of_mul_lt_mul_right _ (Nat.zero_le D)
    have ht := Nat.mul_lt_mul_of_pos_left h₄ hd
    nlinarith only [ht, Nat.mul_le_mul_left q h₂]

theorem farey {a b c d p q : ℕ} (h : b*c = a*d+1)
    (h₁ : a*q < b*p) (h₂ : d*p < c*q) : b+d ≤ q := by
  have hu : a*q+1 ≤ b*p := h₁
  have hv : d*p+1 ≤ c*q := h₂
  nlinarith only [congrArg (fun t : ℕ => t*q) h,
    Nat.mul_le_mul_left d hu, Nat.mul_le_mul_left b hv]

theorem sharp_gap {D l u N : ℕ} (a b c d : ℕ)
    (hb : 0 < b) (hd : 0 < d) (h₁ : a*D ≤ b*l)
    (h₂ : d*u ≤ c*D) (h₃ : b*c = a*d+1) (hs : b+d = N+1)
    (hl : (b+d)*l < (a+c)*D) (hr : (a+c)*D < (b+d)*u) :
    Clear D l u N ∧ ¬ Clear D l u (N+1) := by
  constructor
  · intro p q hq
    by_contra! h
    obtain ⟨h₅,h₆⟩ := inside_neighbours h₁ h₂ h.1 h.2 hb hd
    have h₇ := farey h₃ h₅ h₆
    omega
  · intro h
    rcases h (a+c) (b+d) hs.le with h|h
    · exact hl.not_ge h
    · exact hr.not_ge h

theorem peak :
    Clear (10^48) 234315139166000134407160210835313169332914498459 234315139166000134407160210835313169332914498460
      5642844580865665957299552 ∧
    ¬ Clear (10^48) 234315139166000134407160210835313169332914498459 234315139166000134407160210835313169332914498460
      5642844580865665957299553 := by
  apply sharp_gap 17447804990578289776670 74462986270031080012659
    1304756108267069928197959 5568381594595634877286894 <;> norm_num

theorem left :
    Clear (10^48) 602348615758128207885969126802201848464857894127 602348615758128207885969126802201848464857894128
      3995789045304645756254052 ∧
    ¬ Clear (10^48) 602348615758128207885969126802201848464857894127 602348615758128207885969126802201848464857894128
      3995789045304645756254053 := by
  apply sharp_gap 124911819617343115545243 207374627166904934429336
    2281946180683402896807212 3788414418137740821824717 <;> norm_num

theorem right :
    Clear (10^48) 661454138741635854991097039317179141102558499018 661454138741635854991097039317179141102558499019
      708888708784840030693414 ∧
    ¬ Clear (10^48) 661454138741635854991097039317179141102558499018 661454138741635854991097039317179141102558499019
      708888708784840030693415 := by
  apply sharp_gap 27449357488329567619221 41498504402058467167906
    441448012844617105984165 667390204382781563525509 <;> norm_num

theorem at_floor :
    Clear (10^25) 6273125815791109934155538 6273125815791109934155539
      4250006592103 ∧
    ¬ Clear (10^25) 6273125815791109934155538 6273125815791109934155539
      4250006592104 := by
  apply sharp_gap 609773405379 972040770877
    2056309201642 3277965821227 <;> norm_num

theorem correction {r η e k : ℝ} (h₁ : η < 1)
    (h₂ : r ≤ e*k+η*r) : r ≤ e*k/(1-η) := by
  apply (le_div_iff₀ (by linarith : 0 < 1-η)).mpr
  linarith

/-- At a minimum lying in the left half, bound its depth by the
right-hand secant. Arguments can be reversed for the other half. -/
theorem depth {a b c x y m u : ℝ} (h₁ : a ≤ x) (h₂ : b < c)
    (h₃ : m ≤ u) (h₄ : (c-b)*(m-y) ≤ (b-x)*(u-m)) :
    m-(u-m)*(b-a)/(c-b) ≤ y := by
  rw [sub_le_comm, le_div_iff₀ (by linarith : 0 < c-b)]
  nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₃)]

#print axioms inside_neighbours
#print axioms farey
#print axioms sharp_gap
#print axioms peak
#print axioms left
#print axioms right
#print axioms at_floor
#print axioms correction
#print axioms depth
end FiveQuestions.Count
