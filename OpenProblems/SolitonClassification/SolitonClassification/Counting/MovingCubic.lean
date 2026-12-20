import SolitonClassification.Counting.FlatSpeed

/-! # Uniform integration of the quadratic velocity by one mean-value step. -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Sheets
open Cycles Cycles.Discrete Reflection SlowStress Mirror

namespace Counting
open Series

open LocalArc

variable {f g : ℕ → Track} {x y H : ℕ → ℝ} {B C : ℝ}

theorem small_ratio {u P : ℕ → ℝ} (v : ∀ n, |u n| ≤ |x n|) (p : Tendsto P atTop (𝓝 B)) :
    Tendsto (fun n => (P n-B)*(u n/x n)^2) atTop (𝓝 0) := by
  have z := (p.sub_const B).abs
  rw [sub_self,abs_zero] at z
  have b (n : ℕ) : |(P n-B)*(u n/x n)^2| ≤ |P n-B| := by
    rw [abs_mul,abs_pow,abs_div]
    apply mul_le_of_le_one_right (abs_nonneg _)
    apply pow_le_one₀ (by positivity)
    by_cases i : x n=0
    · simp [i]
    exact (div_le_one (abs_pos.mpr i)).mpr (v n)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using! z.neg) z
    (fun n => (abs_le.mp (b n)).1) (fun n => (abs_le.mp (b n)).2)

theorem cubic_sub (f : ℝ → ℝ) (h : Differentiable ℝ f) (B t : ℝ) :
    HasDerivAt (fun y => f y-B*y^3/3) (deriv f t-B*t^2) t := by
  apply ((h t).hasDerivAt.sub (((hasDerivAt_pow 3 t).const_mul B).div_const 3)).congr_deriv
  norm_num
  ring

theorem scale_cubic (B H P Q u x : ℝ) (h : H≠0) :
    H*((P*u^2+H⁻¹*Q-B*u^2)*x+B*x^3/3)=
      ((P-B)*(u/x)^2+B/3)*(H*x^3)+Q*x := by
  by_cases i : x=0
  · simp [i]
  field_simp
  ring

theorem FlatSpeed.along_x (h : FlatSpeed f H B) (k : ∀ n, 0<H n)
    (v : Tendsto x atTop (𝓝 0)) :
    ∃ U W : ℕ → ℝ, Tendsto U atTop (𝓝 (B/3)) ∧ Tendsto W atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, H n*((f n).X (x n)-(f n).X 0)=U n*(H n*x n^3)+W n := by
  obtain ⟨u,a,r,e⟩ := small_mean (fun n t => (f n).X t-B*t^3/3)
    (h.diff.mono fun _ z t => (cubic_sub _ z.1 B t).differentiableAt) v
  obtain ⟨P,Q,p,q,t⟩ := h.horizontal u a
  have m := (small_ratio r p).add_const (B/3)
  rw [zero_add] at m
  have j := q.mul v
  rw [mul_zero] at j
  refine ⟨_,_,m,j,?_⟩
  filter_upwards [h.diff,e,t] with n c d l
  rw [(cubic_sub _ c.1 B _).deriv,l] at d
  simp only [zero_pow (by decide : 3≠0),mul_zero,zero_div,sub_zero] at d
  rw [←scale_cubic _ _ _ _ _ _ (k n).ne']
  congr 1
  linarith

end Counting
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.FlatSpeed.along_x
