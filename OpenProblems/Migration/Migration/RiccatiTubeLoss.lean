import Migration.RiccatiCurvatureTube

noncomputable section
namespace MigrationGeometry.NormalJacobi

private theorem abs_sum_pair {k K V a : ℝ} (v : |k|≤V) (dk : |K-k|≤a) :
    |K|≤V+a ∧ |K+k|≤2*V+a := by
  have H:=abs_add_le (K-k) k
  rw [sub_add_cancel] at H
  constructor
  · linarith
  · linarith [abs_add_le K k]

theorem square_difference {k K V a : ℝ} (v : |k|≤V) (dk : |K-k|≤a) :
    |K^2-k^2|≤(2*V+a)*a := by
  rw [show K^2-k^2=(K+k)*(K-k) by ring,abs_mul]
  exact mul_le_mul (abs_sum_pair v dk).2 dk (abs_nonneg _) ((abs_nonneg _).trans (abs_sum_pair v dk).2)

theorem fourth_difference {k K V a : ℝ} (v : |k|≤V) (dk : |K-k|≤a) :
    |K^4-k^4|≤4*(V+a)^3*a := by
  have hn:= (abs_nonneg _).trans v
  have an:= (abs_nonneg _).trans dk
  have vp : 0≤V+a := by linarith
  have hh:= (abs_sum_pair v dk).1
  have h₁ : |K^2+k^2|≤2*(V+a)^2 := by
    rw [abs_of_nonneg (by positivity)]
    have p:=pow_le_pow_left₀ (abs_nonneg K) hh 2
    have q:=pow_le_pow_left₀ (abs_nonneg k) (v.trans (by linarith : V ≤ V+a)) 2
    rw [sq_abs] at p q
    linarith
  have h₂ : |K^2-k^2|≤(2*(V+a))*a := (square_difference v dk).trans
    (mul_le_mul_of_nonneg_right (by linarith) an)
  rw [show K^4-k^4=(K^2+k^2)*(K^2-k^2) by ring,abs_mul]
  calc
    _ ≤ (2*(V+a)^2)*((2*(V+a))*a) := mul_le_mul h₁ h₂ (abs_nonneg _) (by positivity)
    _ = _ := by ring

theorem product_difference {k K w W V B a b : ℝ}
    (v : |k|≤V) (u : |w|≤B) (dk : |K-k|≤a) (dw : |W-w|≤b) :
    |K*W-k*w|≤ V*b+(B+b)*a := by
  rw [show K*W-k*w=k*(W-w)+W*(K-k) by ring]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul v dw (abs_nonneg _) ((abs_nonneg _).trans v))
    (mul_le_mul (abs_sum_pair u dw).1 dk (abs_nonneg _) ((abs_nonneg _).trans (abs_sum_pair u dw).1))

/-- The row inequalities are exactly the two rational comparisons used by
the spatial-curvature enclosure. -/
theorem riccati_tube_loss {k K w W V B a b m : ℝ}
    (v : |k|≤V) (u : |w|≤B) (dk : |K-k|≤a) (dw : |W-w|≤b)
    (row₀ : (2*B+b)*b/2+5*(V+a)^3*a+(7/2)*(V*b+(B+b)*a)≤m)
    (row₁ : (5/2)*(2*V+a)*a+(7/2)*(V*b+(B+b)*a)≤m) :
    ((W^2-w^2)/2-(5/4)*(K^4-k^4)+|7*(K*W-k*w)|/2≤m) ∧
    ((5/2)*(K^2-k^2)+|7*(K*W-k*w)|/2≤m) := by
  have hk:= (le_abs_self _).trans (square_difference v dk)
  have hw:= (le_abs_self _).trans (square_difference u dw)
  have hq:= (neg_le_abs _).trans (fourth_difference v dk)
  have hc:=product_difference v u dk dw
  rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤7)]
  constructor <;> linarith

end MigrationGeometry.NormalJacobi
#print axioms MigrationGeometry.NormalJacobi.riccati_tube_loss
