module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! Relations for the short open chains and the volume in the five-gap count. -/
public noncomputable section
namespace FiveQuestions.FiveReturn

theorem trimer {Pu Pv Qu Qv : ℝ} :
    (∃ b, b=Pu ∧ b=Pv*(-1) ∧ b=Qv-Qu) ↔
    Pu+Pv=0 ∧ (Pu+2*Qu)-(Pv+2*Qv)=0 := by
  constructor
  · rintro ⟨b,h,k,l⟩
    constructor <;> linarith
  · rintro ⟨h,k⟩
    exact ⟨Pu,rfl,by linarith,by linarith⟩

theorem root_condition {a b s t v D : ℝ}
    (ha : a ≠ 0) (hv : v ≠ 0) (hd : D ≠ 0) :
    (a*(s/D)-b*(t/D))*v=0 ↔ s=(b/a)*t := by
  rw [mul_eq_zero,or_iff_left hv,sub_eq_zero]
  field_simp

theorem cubic {x c t : ℝ} {i j : ℕ} (h : x=c*t^i) :
    x*(x*t^j)*(x-x*t^j) = c^3*t^(3*i+j)*(1-t^j) := by
  rw [h,pow_add,Nat.mul_comm 3,pow_mul]
  ring

theorem amplitude_lower {x y : ℝ} (hy : |y| ≤ x) :
    1-x ≤ |1-y| := by
  exact le_trans (by linarith only [hy,le_abs_self y] : 1-x ≤ 1-y) (le_abs_self _)

theorem consecutive {a b c d e f g h p q : ℝ}
    (det : a*d-b*c ≠ 0)
    (l : a*e+b*f=0) (r : c*g+d*h=0)
    (h₁ : a*p+b*q=a*g+b*h) (h₂ : c*p+d*q=c*e+d*f) :
    p=e+g ∧ q=f+h := by
  constructor
  · apply sub_eq_zero.mp
    apply (mul_eq_zero.mp ?_).resolve_left det
    linear_combination d*h₁-b*h₂-d*l+b*r
  · apply sub_eq_zero.mp
    apply (mul_eq_zero.mp ?_).resolve_left det
    linear_combination -c*h₁+a*h₂+c*l-a*r

theorem no_phase {R arg L ξ π₀ : ℝ} (hR : 0 < R) (hr : R ≤ 1)
    (ha : |arg| ≤ 46/100*R) (hL : 48/100*R ≤ |L|) (hU : |L| ≤ 7/10)
    (hξ : 4 ≤ ξ) (hk : ξ ≤ 41/10) (hp : 3 ≤ π₀) :
    ∀ n : ℤ, ξ*L-arg ≠ 2*π₀*(n:ℝ) := by
  have hg : |arg| < |ξ*L| := by
    rw [abs_mul,abs_of_pos (by linarith only [hξ] : 0 < ξ)]
    linarith only [mul_le_mul_of_nonneg_right hξ (abs_nonneg L),ha,hL,hR]
  have ht : |ξ*L-arg| < 2*π₀ := by
    apply lt_of_le_of_lt (abs_sub _ _)
    rw [abs_mul,abs_of_pos (by linarith only [hξ] : 0 < ξ)]
    linarith only [mul_le_mul_of_nonneg_right hk (abs_nonneg L),hr,hp,hU,ha]
  intro n he
  rw [he,abs_mul,abs_of_pos (by linarith : 0 < 2*π₀)] at ht
  have hn : |(n:ℝ)| < 1 := (mul_lt_mul_iff_right₀ (show 0 < 2*π₀ by linarith)).mp
    (by simpa using ht)
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hn
  have hl : -1 < n := by exact_mod_cast h₁
  have hu : n < 1 := by exact_mod_cast h₂
  have hzero : n = 0 := by omega
  rw [hzero,Int.cast_zero,mul_zero] at he
  rw [sub_eq_zero.mp he] at hg
  exact (lt_irrefl _ hg)

theorem sharp_ratio {k l p q α β c s : ℝ}
    (hk : 0 < k) (hl : 0 < l) (hp : 0 < p) (hq : 0 < q)
    (hβ : 0 < β) (hc : c ≤ 1) (ht : β*(1-c)<α*s) :
    (β*(k*p*q*c+l*q^2)-α*k*p*q*s)*p <
      (β*(k*p^2+l*p*q*c)+α*l*p*q*s)*q := by
  have hpos := mul_lt_mul_of_pos_right ht
    (by positivity : 0 < p*q*(k*p+l*q))
  have hex := mul_nonneg (sub_nonneg.mpr hc)
    (by positivity : 0 ≤ β*k*p^2*q)
  linarith only [hpos,hex]

theorem sorted_tests {a b c d : ℝ} (hb : 0 < b) (hc : 0 < c) :
    (2*min a (a+b)+max a (a+b)>a+b+c+d ↔ c+d<2*a) ∧
    (2*min a (a+b+c)+max a (a+b+c)>a+b+c+d ↔ d<2*a) ∧
    (2*min (a+b) (a+b+c)+max (a+b) (a+b+c)>a+b+c+d ↔ d<2*a+2*b) := by
  have h : a ≤ a+b := by linarith
  have k : a+b ≤ a+b+c := by linarith
  rw [min_eq_left h,max_eq_right h,min_eq_left (h.trans k),
    max_eq_right (h.trans k),min_eq_left k,max_eq_right k]
  exact ⟨by constructor <;> intro <;> linarith,
    by constructor <;> intro <;> linarith,by constructor <;> intro <;> linarith⟩

theorem strictest {a b c d : ℝ} (hb : 0 < b) (hc : 0 < c) :
    (c+d<2*a → d<2*a) ∧ (d<2*a → d<2*a+2*b) :=
  ⟨fun _ => by linarith,fun _ => by linarith⟩

theorem coefficient :
    (2:ℝ)/5*(1/24)*(1/2*(6/11)*(4/9)+1/3*(4/9)+1/6*(1-5/9*(4/8)))
         =463/71280 := by norm_num

#print axioms trimer
#print axioms root_condition
#print axioms cubic
#print axioms amplitude_lower
#print axioms consecutive
#print axioms no_phase
#print axioms sharp_ratio
#print axioms sorted_tests
#print axioms strictest
#print axioms coefficient
end FiveQuestions.FiveReturn
