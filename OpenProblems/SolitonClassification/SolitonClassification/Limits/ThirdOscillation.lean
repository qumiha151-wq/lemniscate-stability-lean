import SolitonClassification.Limits.LocalEquation
import SolitonClassification.Limits.ShortUniqueness

/-! # A low-stress window contains at most three distinct roots -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

def spacing (C : ℝ) := 1/(14*C+1)

theorem spacing_pos {C : ℝ} (h : 1≤C) : 0<spacing C := by
  have := zero_lt_one.trans_le h
  unfold spacing;positivity

theorem spacing_le {C : ℝ} (h : 1≤C) : spacing C≤1 := by
  unfold spacing
  exact (div_le_one (by linarith)).mpr (by linarith)

theorem third_oscillation {G f g : ℝ → ℝ} {s t C M : ℝ} (b : ℝ) (c : 1≤C)
    (cap : ∀ x∈Icc s t, f x^2≤4*C) (r : ∀ x, |G x|≤C)
    (u : 0≤M) (m : ∀ x∈Icc s t, |f x|≤M ∧ |g x|≤M) (x : ℝ) (i : x∈Icc s t)
    (y : ℝ) (j : y∈Icc s t) :
    |(f x*G x-3/2*f x^2*g x-b)-(f y*G y-3/2*f y^2*g y-b)|≤14*C*M := by
  have v : 0<C := zero_lt_one.trans_le c
  have h (a : ℝ) (p : a∈Icc s t) : |f a*G a-3/2*f a^2*g a|≤7*C*M := by
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg (f a)),
      abs_of_pos (by norm_num : (0:ℝ)<3/2)]
    calc
      _ ≤ M*C+3/2*(4*C)*M := by
        gcongr
        · exact (m a p).1
        · exact r a
        · exact cap _ p
        · exact (m a p).2
      _ = _ := by ring
  rw [sub_sub_sub_cancel_right]
  exact (abs_sub _ _).trans ((add_le_add (h x i) (h y j)).trans_eq (by ring))


namespace StressWindow
variable {z : Motion} {C α : ℝ} (a : StressWindow z C α)
include a

theorem low_roots (o : ThirdControl z C) (s t : ℝ) (j : t-s≤spacing C*α^2)
    (w : ∀ x∈Icc s t, z.w x≤2*(C*α^2)) :
    (Icc s t ∩ {x| z.K x=0}).Finite ∧ (Icc s t ∩ {x| z.K x=0}).ncard≤3 := by
  obtain ⟨⟨G,b,r,d⟩,flat⟩ := o
  have u := a.pos
  have c := a.Cpos
  let f (x : ℝ) := z.K x/α
  let g (x : ℝ) := z.J x/α^2
  let j₂ (x : ℝ) := z.F x-f x^3/2
  let k (x : ℝ) := f x*G x-3/2*f x^2*g x-α^2*b
  have df (x : ℝ) : HasDerivAt f (g x/α^2) x := by
    apply ((z.dK x).div_const α).congr_deriv
    unfold g
    field_simp
    linear_combination z.J x*a.eq
  have dg (x : ℝ) : HasDerivAt g (j₂ x/α^2) x := by
    apply ((z.dJ x).div_const (α^2)).congr_deriv
    unfold j₂ f
    field_simp
    linear_combination -z.K x^3*a.eq
  have dj (x : ℝ) : HasDerivAt j₂ (k x/α^2) x := by
    apply ((d x).sub (((df x).pow 3).div_const 2)).congr_deriv
    unfold k f
    norm_num
    field_simp
    linear_combination 2*α*z.K x*G x*a.eq
  apply at_most_three
  intro x ix y iy z' iz v iv l m n
  have e (x : ℝ) (i : x∈Icc s t ∩ {x| z.K x=0}) : f x=0 := by
    rw [show f x=z.K x/α from rfl,show z.K x=0 from i.2,zero_div]
  have p := sq_pos_of_pos u
  obtain ⟨eg,ej,ek⟩ := three_rolle p df dg dj l m n (e x ix) (e y iy) (e z' iz) (e v iv)
  have len : 14*C*(v-x)<α^2 := by
    have bnd : v-x≤spacing C*α^2 := by linarith [ix.1.1,iv.1.2]
    rw [spacing,div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at bnd
    linarith
  have cap (y : ℝ) (i : y∈Icc x v) : f y^2≤4*C := by
    have h := w y ⟨ix.1.1.trans i.1,i.2.trans iv.1.2⟩
    have q := z.K_bound y
    rw [show f y=z.K y/α from rfl,div_pow,div_le_iff₀ p]
    nlinarith [z.r_sq y,sq_abs (z.K y),z.r_nn y,abs_nonneg (z.K y)]
  have t' := l.trans (m.trans n)
  have b' := short_uniqueness t'.le p (by linarith [a.large]) len df dg dj
    (fun _ => third_oscillation (α^2*b) a.large cap r)
    ⟨x,left_mem_Icc.mpr t'.le,e x ix⟩ eg ej ek
  exact flat _ _ t' fun y i => (div_eq_zero_iff.mp (b' y i)).resolve_right u.ne'

end StressWindow

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.StressWindow.low_roots
