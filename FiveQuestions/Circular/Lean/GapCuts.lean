module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Ring.GeomSum

/-! Collapsing the edges shorter than the second largest scale,
the slope ratio of a repeated AB pair and the four-gap count. -/
public noncomputable section
open Finset
namespace FiveQuestions.GapCuts

/-- Eliminate all inner variables of an arbitrary finite path. The first
and last readings need not vanish. -/
theorem eliminate {n : ℕ} {w u v l : ℕ → ℝ} {b : ℝ}
    (seam : ∀ j < n, w j*v j = w (j+1)*u (j+1))
    (rows : ∀ j ≤ n, u j-v j = l j*b) :
    w 0*u 0-w n*v n = (∑ j ∈ range (n+1), w j*l j)*b := by
  induction n with
  | zero =>
    rw [sum_range_succ,sum_range_zero,zero_add]
    linarith only [congrArg (fun t => w 0*t) (rows 0 le_rfl)]
  | succ n ih =>
    have hi := ih (fun j hj => seam j (by omega))
      (fun j hj => rows j (by omega))
    rw [sum_range_succ]
    linarith only [hi,seam n (by omega),
      congrArg (fun t => w (n+1)*t) (rows (n+1) le_rfl)]

theorem kernel {n : ℕ} {w u v l : ℕ → ℝ} {b : ℝ}
    (seam : ∀ j < n, w j*v j = w (j+1)*u (j+1))
    (rows : ∀ j ≤ n, u j-v j = l j*b)
    (pos : ∀ j ≤ n, 0 < w j ∧ 0 < l j)
    (hl : u 0 = 0) (hr : v n = 0) :
    b = 0 ∧ ∀ j ≤ n, u j = 0 ∧ v j = 0 := by
  have he := eliminate seam rows
  have hp : 0 < ∑ j ∈ range (n+1), w j*l j := by
    apply sum_pos _ (nonempty_range_iff.mpr (by omega))
    intro j hj
    obtain ⟨ha,hd⟩ := pos j (Nat.le_of_lt_succ (mem_range.mp hj))
    exact mul_pos ha hd
  rw [hl,hr,mul_zero,mul_zero,sub_self] at he
  have hb := (mul_eq_zero.mp he.symm).resolve_left hp.ne'
  refine ⟨hb, ?_⟩
  intro j hj
  induction j with
  | zero =>
    have hh := rows 0 hj
    exact ⟨hl, by rw [hb,mul_zero] at hh; linarith⟩
  | succ j ih =>
    obtain ⟨_,hv⟩ := ih (by omega)
    have hh := seam j (by omega)
    rw [hv,mul_zero] at hh
    have hu := (mul_eq_zero.mp hh.symm).resolve_left (pos _ hj).1.ne'
    have hrow := rows _ hj
    rw [hb,mul_zero] at hrow
    exact ⟨hu, by linarith⟩

theorem signed_ratio {a d : ℝ} (h : 0 < a*d) : 0 < a/d := by
  have hd : d ≠ 0 := right_ne_zero_of_mul h.ne'
  rw [show a/d = (a*d)/d^2 by field_simp]
  exact div_pos h (sq_pos_of_ne_zero hd)

theorem endpoint_weights {a d : ℝ} (h : 0 < a*d) :
    0 < a/d ∧ 1*a=(a/d)*d ∧ (a/d)*d=1*a := by
  have hd : d ≠ 0 := right_ne_zero_of_mul h.ne'
  simp [signed_ratio h,div_mul_cancel₀ _ hd]

theorem unequal {p q α β cos sin : ℝ}
    (hp : q < p) (hq : 0 < q) (ha : 0 < α) (hb : 0 < β)
    (hc : cos ≤ 1) (hs : 0 < sin) :
    (β*(q^2+p*q*cos)-α*p*q*sin)*p <
      (β*(p^2+p*q*cos)+α*p*q*sin)*q := by
  have hp' := hq.trans hp
  have hh := mul_pos (mul_pos (mul_pos ha (add_pos hp' hq)) hs) (mul_pos hp' hq)
  have hg := mul_nonneg (mul_nonneg (mul_nonneg hb.le
      (sub_nonneg.mpr hp.le)) (sub_nonneg.mpr hc)) (mul_nonneg hp'.le hq.le)
  linarith only [hh,hg]

/-- A repeated nonunit ratio has no vanishing geometric tail. -/
theorem tail {ν : ℂ} (h : ‖ν‖ ≠ 1) {n : ℕ} (hn : n ≠ 0) :
    ∑ j ∈ range n, ν^j ≠ 0 := by
  intro he
  have hw := geom_sum_mul ν n
  rw [he,zero_mul] at hw
  have hp := congrArg norm (sub_eq_zero.mp hw.symm)
  rw [norm_pow,norm_one] at hp
  exact h (by
    rcases lt_or_gt_of_ne h with hh|hh
    · exact False.elim ((pow_lt_pow_left₀ hh (norm_nonneg _) hn).ne
        (by rw [hp,one_pow]))
    · exact False.elim ((pow_lt_pow_left₀ hh zero_le_one hn).ne
        (by rw [hp,one_pow])))

theorem affine_cycle {ι : Type*} [Fintype ι] (f : Equiv.Perm ι)
    (x : ι → ℂ) (ν d : ℂ) (hν : ‖ν‖ ≠ 1)
    (h : ∀ j, x (f j) = ν*x j+d) :
    ∀ j, (1-ν)*x j = d := by
  let y (j : ι) := (1-ν)*x j-d
  have hm (j : ι) : y (f j) = ν*y j := by unfold y; rw [h]; ring
  have he : (∑ j, ‖y j‖) = ‖ν‖ * ∑ j, ‖y j‖ := by
    calc
      _ = ∑ j, ‖y (f j)‖ := (Equiv.sum_comp f (fun i => ‖y i‖)).symm
      _ = _ := by simp_rw [hm,norm_mul]; rw [mul_sum]
  have hs := (mul_eq_zero.mp (show (1-‖ν‖)*(∑ j, ‖y j‖) = 0 by
    linarith only [he])).resolve_left (sub_ne_zero.mpr (Ne.symm hν))
  intro j
  have hh := (sum_eq_zero_iff_of_nonneg
    (s := univ) (f := fun i => ‖y i‖) (fun _ _ => norm_nonneg _)).mp hs j (mem_univ j)
  exact sub_eq_zero.mp (norm_eq_zero.mp hh)

theorem window_shift {x y d g : ℝ} (hxy : x ≤ y)
    (hg : g=2*min x y+max x y) :
    d < g ↔ d-y < 2*x := by
  rw [min_eq_left hxy,max_eq_right hxy] at hg
  constructor <;> intro h <;> linarith

/-- Swap 4a and 2c in ordered spacings with sum one.
The two strict sides are interchanged, even arbitrarily near a face. -/
theorem flip {a b c e : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (h : 4*a+3*b+2*c+e=1) :
    0 < c/2 ∧ 0 < 2*a ∧ 4*(c/2)+3*b+2*(2*a)+e=1 ∧
    (c < 2*a ↔ 2*(c/2) < 2*a) ∧ b+e < 1 := by
  exact ⟨by positivity,by positivity,by linarith,
    by constructor <;> intro h0 <;> linarith,by linarith⟩

theorem length_test {a b c : ℝ} (hb : 0 < b) :
    (2*min a (a+b)+max a (a+b)>a+b+c ↔ c<2*a) ∧
    (2*min (c/2) (c/2+b)+max (c/2) (c/2+b)>c/2+b+2*a ↔ 2*a<c) := by
  rw [min_eq_left (show a ≤ a+b by linarith),max_eq_right (show a ≤ a+b by linarith),
    min_eq_left (show c/2 ≤ c/2+b by linarith),max_eq_right (show c/2 ≤ c/2+b by linarith)]
  constructor <;> constructor <;> intro h <;> linarith

theorem fractions : (2:ℝ)/3*(1/2)=1/3 ∧
    (2:ℝ)/4*(1/6)*(1/3+2/3*(1/2))=1/18 := by norm_num

#print axioms eliminate
#print axioms kernel
#print axioms signed_ratio
#print axioms endpoint_weights
#print axioms unequal
#print axioms tail
#print axioms affine_cycle
#print axioms window_shift
#print axioms flip
#print axioms length_test
#print axioms fractions
end FiveQuestions.GapCuts
