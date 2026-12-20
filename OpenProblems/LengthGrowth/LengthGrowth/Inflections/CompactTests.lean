import LengthGrowth.Inflections.SixEnergy

/-! # Uniform approximation of arbitrary continuous tests by scaled unit Lipschitz tests -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Inflections
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront

open LengthGrowth.RotatingFront.Rows
open LengthGrowth.RotatingFront.Rows.Join
open LengthGrowth.Winding


theorem compact_tests {S : Set ℂ} (c : IsCompact S) (i : S.Nonempty)
    {f : ℂ → ℝ} (h : ContinuousOn f S) {ε : ℝ} (he : 0 < ε) :
    ∃ (D : ℝ) (g : ℂ → ℝ), 0 < D ∧ Winding.Test g ∧
      ∀ x ∈ S, ∀ y, |f x - D*g y| ≤ ε + D*‖x-y‖ := by
  obtain ⟨B,b⟩ := c.exists_bound_of_continuousOn h
  obtain ⟨δ,d,r⟩ := Metric.uniformContinuousOn_iff.mp
    (c.uniformContinuousOn_of_continuous h) ε he
  let D := (2*|B|+1)/δ
  have p : 0 < D := by unfold D; positivity
  have upper (x) (hx : x ∈ S) (y) (hy : y ∈ S) :
      f x - f y ≤ ε + D*‖x-y‖ := by
    rcases lt_or_ge ‖x-y‖ δ with u|u
    · have a := r _ hx _ hy (by rwa [dist_eq_norm])
      rw [Real.dist_eq] at a
      linarith [le_abs_self (f x-f y),mul_nonneg p.le (norm_nonneg (x-y))]
    have a := mul_le_mul_of_nonneg_left u p.le
    rw [show D*δ = 2*|B|+1 from div_mul_cancel₀ _ d.ne'] at a
    have w (z) (hz : z ∈ S) := abs_le.mp (show |f z| ≤ B by simpa using b z hz)
    linarith [le_abs_self B,w x hx,w y hy]
  let F := fun x y => f y/D + ‖x-y‖
  have m (x) : ∃ y ∈ S, IsMinOn (F x) S y := c.exists_isMinOn i
    ((h.div_const D).add ((continuous_const.sub continuous_id).norm.continuousOn))
  choose w hw u using m
  let g := fun x => F x (w x)
  have s (x y) : g x - g y ≤ ‖x-y‖ := by
    have a : g x ≤ F x (w y) := u x (hw y)
    have j := dist_triangle x y (w y)
    simp only [dist_eq_norm] at j
    unfold g F at a ⊢
    linarith only [a,j]
  have t : Winding.Test g := fun x y => abs_le.mpr
    ⟨by have a := s y x; rw [norm_sub_rev] at a; linarith,s x y⟩
  refine ⟨D,g,p,t,fun x hx y => ?_⟩
  have a : |f x - D*g x| ≤ ε := by
    have v : g x ≤ F x x := u x hx
    simp only [F, sub_self, norm_zero, add_zero] at v
    have j := (le_div_iff₀ p).mp v
    have k : D*g x = f (w x)+D*‖x-w x‖ := by
      unfold g F
      rw [mul_add,mul_div_cancel₀ _ p.ne']
    rw [abs_le]
    constructor <;> linarith [upper x hx _ (hw x)]
  apply (abs_sub_le (f x) (D*g x) (D*g y)).trans
  rw [← mul_sub,abs_mul,abs_of_pos p]
  exact add_le_add a (mul_le_mul_of_nonneg_left (t x y) p.le)

end LengthGrowth.Inflections

#print axioms LengthGrowth.Inflections.compact_tests
