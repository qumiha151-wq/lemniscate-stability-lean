import LengthGrowth.ActualFlow.QuadLocal
import LengthGrowth.ActualFlow.QuadProducts

/-! Difference bound for the full nonlinear part of the curvature equation.
Only the second derivatives at the evaluation point are needed. -/

noncomputable section
open Set
namespace LengthGrowth.RotatingFront.Rows.Join

private theorem absorb_quadratic {A B s δ ε p q z t : ℝ} (ha : 0 < A) (hb : 0 < B)
    (hs : 0 ≤ s) (hδ : 0 ≤ δ) (he : 0 ≤ ε) (hp : |p| ≤ ε) (hq : |q| ≤ ε) :
    A * (δ * (|p| + |q| + |z|) + |t| * |p|) + B * (1+s) * δ * ε ≤
      (2*A+B) * ((1+s)*δ*ε + δ * |z| + ε * |t|) := by
  calc
    _ ≤ A * (δ * (ε + ε + |z|) + |t| * ε) + B * (1+s) * δ * ε := by gcongr
    _ ≤ _ := by
      linarith only [show 0 ≤ A*s*δ*ε by positivity,
        show 0 ≤ (A+B)*(δ*|z| + ε*|t|) by positivity]

theorem quad_point {D : ℝ} (hD : 0 < D) :
    ∃ C : ℝ, 0 < C ∧ ∀ {s δ ε : ℝ} {K u w : ℝ → ℝ},
      0 ≤ s → 0 ≤ δ → 0 ≤ ε → δ ≤ 1 →
      ContDiff ℝ 2 K → ContDiff ℝ 2 u → ContDiff ℝ 2 w →
      (∀ x ∈ Icc (0:ℝ) s, |K x| ≤ D ∧ |deriv K x| ≤ D ∧ |deriv (deriv K) x| ≤ D) →
      (∀ x ∈ Icc (0:ℝ) s, |u x| ≤ δ ∧ |deriv u x| ≤ δ ∧ |w x| ≤ δ ∧ |deriv w x| ≤ δ) →
      (∀ x ∈ Icc (0:ℝ) s, |u x - w x| ≤ ε ∧ |deriv u x - deriv w x| ≤ ε) →
      |bNonlin K u s - bNonlin K w s| ≤
        C * ((1+s)*δ*ε + δ * |deriv (deriv u) s - deriv (deriv w) s| +
          ε * |deriv (deriv w) s|) := by
  obtain ⟨A,hA,ha⟩ := local_quad_lip hD
  obtain ⟨B,hB,hb⟩ := quad_products hD
  refine ⟨2*A+B, by positivity, ?_⟩
  intro s δ ε K u w hs hδ he h₁ hK hu hw h H hd
  have hx : s ∈ Icc 0 s := ⟨hs, le_rfl⟩
  obtain ⟨hk,hp,hq⟩ := h s hx
  obtain ⟨hu₀,hu₁,hw₀,hw₁⟩ := H s hx
  have hl := ha (z := deriv (deriv u) s) (t := deriv (deriv w) s)
    hk hp hq h₁ hu₀ hu₁ hw₀ hw₁
  have hr := hb hs he h₁ hK (hu.of_le (by norm_num)) (hw.of_le (by norm_num)) h H hd
  unfold bNonlin
  rw [add_assoc (localQuadratic _ _ _ (u s) _ _),
    add_assoc (localQuadratic _ _ _ (w s) _ _), add_sub_add_comm]
  exact (abs_add_le _ _).trans ((add_le_add hl hr).trans
    (absorb_quadratic hA hB hs hδ he (hd s hx).1 (hd s hx).2))

#print axioms quad_point

end LengthGrowth.RotatingFront.Rows.Join
