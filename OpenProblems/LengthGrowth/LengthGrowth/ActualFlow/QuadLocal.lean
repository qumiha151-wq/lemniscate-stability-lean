import LengthGrowth.ActualFlow.ScaleAlgebra

/-! Quadratic differences of the local remainder. Second derivatives enter
affinely and are kept outside the compact set used to bound the coefficients. -/

noncomputable section
open Metric
namespace LengthGrowth.RotatingFront.Rows.Join

set_option maxHeartbeats 850000

/-- A uniform bound on the coefficients of a finite family on a box. -/
private theorem box_bound {n m : ℕ} (F : (Fin n → ℝ) → Fin m → ℝ)
    (hF : Continuous F) {r : ℝ} (hr : 0 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : Fin n → ℝ, (∀ i, |s i| ≤ r) → ∀ j, |F s j| ≤ C := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Fin n → ℝ) r).bddAbove_image hF.norm.continuousOn
  refine ⟨|M|+1, by positivity, fun s hs j => ?_⟩
  have hb : s ∈ closedBall 0 r := by
    rw [mem_closedBall, dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg hr).mpr fun i => by simpa using hs i
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm _ _).trans
    ((hM ⟨s, hb, rfl⟩).trans ((le_abs_self M).trans (le_add_of_nonneg_right zero_le_one)))

private def coeff (s : Fin 6 → ℝ) : Fin 7 → ℝ :=
  let k := s 0
  let p := s 1
  let q := s 2
  let u := s 3
  let w := s 4
  let v := s 5
  let a := -(5/2)*q - (10*k^3 + 10*k^2*u + 5*k*u^2 + u^3)/2
  let b := -(10*k^2 + 5*k*(u+w) + u^2 + u*w + w^2)/2
  ![a, a+w*b, -6*p-3*v, -6*p, -3*(k+w), -(5/2)*(2*k+u), -(5/2)*(2*k+u+w)]

private theorem coeff_cont : Continuous coeff := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [coeff] <;> fun_prop

private theorem split_local (k p q u v z w y t : ℝ) :
    let c := coeff ![k,p,q,u,w,v]
    localQuadratic k p q u v z - localQuadratic k p q w y t =
      (u-w)*(u*c 0 + w*c 1 + v*c 2) +
      (v-y)*(w*c 3 + v*c 4 + y*c 4) + (z-t)*(u*c 5) + (u-w)*t*c 6 := by
  simp [coeff, localQuadratic]
  ring

private theorem three_terms {a b d α β γ δ C : ℝ}
    (ha : |a| ≤ δ) (hb : |b| ≤ δ) (hd : |d| ≤ δ)
    (hα : |α| ≤ C) (hβ : |β| ≤ C) (hγ : |γ| ≤ C) :
    |a*α + b*β + d*γ| ≤ 3*(δ*C) := by
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  rw [abs_mul, abs_mul, abs_mul]
  have hδ := (abs_nonneg _).trans ha
  exact (add_le_add (add_le_add (mul_le_mul ha hα (abs_nonneg _) hδ)
    (mul_le_mul hb hβ (abs_nonneg _) hδ)) (mul_le_mul hd hγ (abs_nonneg _) hδ)).trans_eq
    (by ring)

theorem local_quad_lip {D : ℝ} (hD : 0 < D) :
    ∃ C : ℝ, 0 < C ∧ ∀ {k p q u v z w y t δ : ℝ},
      |k| ≤ D → |p| ≤ D → |q| ≤ D → δ ≤ 1 →
      |u| ≤ δ → |v| ≤ δ → |w| ≤ δ → |y| ≤ δ →
      |localQuadratic k p q u v z - localQuadratic k p q w y t| ≤
        C * (δ * (|u-w| + |v-y| + |z-t|) + |t| * |u-w|) := by
  obtain ⟨M,hM,hm⟩ := box_bound coeff coeff_cont (show 0 ≤ D+1 by positivity)
  refine ⟨3*M, by positivity, ?_⟩
  intro k p q u v z w y t δ hk hp hq hd hu hv hw hy
  let c := coeff ![k,p,q,u,w,v]
  have hc : ∀ j, |c j| ≤ M := by
    apply hm
    intro i
    fin_cases i <;> simp <;> linarith
  have hδ := (abs_nonneg _).trans hu
  have h₁ := three_terms hu hw hv (hc 0) (hc 1) (hc 2)
  have h₂ := three_terms hw hv hy (hc 3) (hc 4) (hc 4)
  have h₃ : |u*c 5| ≤ 3*(δ*M) := by
    rw [abs_mul]
    exact (mul_le_mul hu (hc 5) (abs_nonneg _) hδ).trans (by linarith [mul_nonneg hδ hM.le])
  have h₄ : |c 6| ≤ 3*M := (hc 6).trans (by linarith)
  rw [split_local]
  refine (abs_add_le _ _).trans
    ((add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl).trans ?_)
  rw [abs_mul (u-w), abs_mul (v-y), abs_mul (z-t), abs_mul ((u-w)*t), abs_mul (u-w) t]
  exact (add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left h₁ (abs_nonneg _))
    (mul_le_mul_of_nonneg_left h₂ (abs_nonneg _)))
    (mul_le_mul_of_nonneg_left h₃ (abs_nonneg _)))
    (mul_le_mul_of_nonneg_left h₄ (by positivity))).trans_eq (by ring)

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.local_quad_lip
