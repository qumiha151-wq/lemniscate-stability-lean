import LengthGrowth.ActualFlow.ScaleEndBound

/-! Dependence of the endpoint integrand on the stretch and background jet.
The background slope enters only through its difference. -/

noncomputable section
namespace LengthGrowth.RotatingFront.Rows.Join

set_option maxHeartbeats 850000

private def poly (k u : ℝ) := 2*k^3 + 3*k^2*u + 2*k*u^2 + u^3/2

variable {D m n k l p q u v δ : ℝ}

private theorem poly_bound (hD : 0 < D) (hk : |k| ≤ D) (hu : |u| ≤ 1) :
    |poly k u| ≤ 2*D^3 + 3*D^2 + 2*D + 1/2 := by
  unfold poly
  refine (abs_add_le _ _).trans
    ((add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl).trans ?_)
  calc
    _ ≤ 2*D^3 + 3*D^2*1 + 2*D*1^2 + 1^3/2 := by
      simp only [abs_div, abs_mul, abs_pow]
      rw [abs_of_pos (by norm_num : (0:ℝ) < 2), abs_of_pos (by norm_num : (0:ℝ) < 3)]
      gcongr
    _ = _ := by ring

private theorem poly_lip (hD : 0 < D) (hk : |k| ≤ D) (hl : |l| ≤ D)
    (hu : |u| ≤ 1) (hd : |k-l| ≤ δ) :
    |poly k u - poly l u| ≤ δ * (6*D^2 + 6*D + 2) := by
  have hδ := (abs_nonneg _).trans hd
  have h : |k^2 + k*l + l^2| ≤ 3*D^2 := by
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    rw [abs_pow, abs_mul, abs_pow]
    calc
      _ ≤ D^2 + D*D + D^2 := by gcongr
      _ = _ := by ring
  have e : poly k u - poly l u = (k-l) *
      (2*(k^2+k*l+l^2) + 3*(k+l)*u + 2*u^2) := by unfold poly; ring
  rw [e, abs_mul]
  refine mul_le_mul hd ?_ (abs_nonneg _) hδ
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  have ha := (abs_add_le k l).trans (add_le_add hk hl)
  calc
    _ ≤ 2*(3*D^2) + 3*(D+D)*1 + 2*1^2 := by
      simp only [abs_mul, abs_pow]
      rw [abs_of_pos (by norm_num : (0:ℝ) < 2), abs_of_pos (by norm_num : (0:ℝ) < 3)]
      gcongr
    _ = _ := by ring

private theorem inv_lip (hm : 1/2 ≤ m) (hn : 1/2 ≤ n) (hd : |m-n| ≤ δ) :
    |m⁻¹ - n⁻¹| ≤ 4*δ := by
  have hi {r : ℝ} (hr : 1/2 ≤ r) : |r⁻¹| ≤ 2 := by
    have h : 0 < r := by linarith
    rw [abs_of_pos (inv_pos.mpr h), inv_eq_one_div]
    exact (div_le_iff₀ h).mpr (by linarith)
  have e : m⁻¹ - n⁻¹ = m⁻¹*n⁻¹*(n-m) := by
    have hp : 0 < m := by linarith
    have hq : 0 < n := by linarith
    field_simp
  rw [e, abs_mul, abs_mul, abs_sub_comm n m]
  exact mul_le_mul ((mul_le_mul (hi hm) (hi hn) (abs_nonneg _) (by norm_num)).trans
    (by norm_num)) hd (abs_nonneg _) (by norm_num)

theorem end_poly_explicit (hD : 0 < D) (hm : 1/2 ≤ m) (hn : 1/2 ≤ n)
    (hn' : n ≤ 3/2) (hk : |k| ≤ D) (hl : |l| ≤ D) (hu : |u| ≤ 1)
    (hmn : |m-n| ≤ δ) (hkl : |k-l| ≤ δ) (hpq : |p-q| ≤ δ) (v : ℝ) :
    |endpointTerm m k p u v - endpointTerm n l q u v| ≤
      endCoeff D * δ * (|u| + |v| + v^2) := by
  have hδ := (abs_nonneg _).trans hmn
  have hn₂ : |n| ≤ 2 := by rw [abs_le]; constructor <;> linarith
  have hC : 4 ≤ endCoeff D := by unfold endCoeff; linarith [sq_nonneg D, pow_nonneg hD.le 3]
  have hb : |m*poly k u - n*poly l u| ≤ endCoeff D * δ := by
    rw [show m*poly k u - n*poly l u = (m-n)*poly k u + n*(poly k u - poly l u) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    refine (add_le_add (mul_le_mul hmn (poly_bound hD hk hu) (abs_nonneg _) hδ)
      (mul_le_mul hn₂ (poly_lip hD hk hl hu hkl) (abs_nonneg _) (by norm_num))).trans ?_
    rw [show δ * (2*D^3 + 3*D^2 + 2*D + 1/2) + 2*(δ * (6*D^2 + 6*D + 2)) =
      (2*D^3 + 15*D^2 + 14*D + 9/2) * δ by ring]
    exact mul_le_mul_of_nonneg_right (by
      unfold endCoeff
      linarith [sq_nonneg D, pow_nonneg hD.le 3]) hδ
  have hp : |2*(p-q)| ≤ endCoeff D * δ := by
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact mul_le_mul (by linarith) hpq (abs_nonneg _) (by linarith)
  have hi := (inv_lip hm hn hmn).trans (mul_le_mul_of_nonneg_right hC hδ)
  have e : endpointTerm m k p u v - endpointTerm n l q u v =
      (2*(p-q)*v - (m*poly k u - n*poly l u)*u) + (m⁻¹ - n⁻¹)*v^2 := by
    unfold endpointTerm poly
    simp only [div_eq_mul_inv]
    ring
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
  rw [abs_mul _ v, abs_mul _ u, abs_mul _ (v^2), abs_of_nonneg (sq_nonneg v)]
  exact (add_le_add (add_le_add (mul_le_mul_of_nonneg_right hp (abs_nonneg _))
    (mul_le_mul_of_nonneg_right hb (abs_nonneg _)))
    (mul_le_mul_of_nonneg_right hi (sq_nonneg v))).trans_eq (by ring)

theorem end_poly {D : ℝ} (hD : 0 < D) :
    ∃ C : ℝ, 0 < C ∧ ∀ {m n k l p q u v δ : ℝ},
      1/2 ≤ m → m ≤ 3/2 → 1/2 ≤ n → n ≤ 3/2 →
      |k| ≤ D → |l| ≤ D → |u| ≤ 1 → |m-n| ≤ δ → |k-l| ≤ δ → |p-q| ≤ δ →
      |endpointTerm m k p u v - endpointTerm n l q u v| ≤
        C * δ * (|u| + |v| + v^2) := by
  refine ⟨endCoeff D, by unfold endCoeff; positivity, ?_⟩
  intro m n k l p q u v δ hm _ hn hn' hk hl hu hmn hkl hpq
  exact end_poly_explicit hD hm hn hn' hk hl hu hmn hkl hpq v

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.end_poly_explicit
#print axioms LengthGrowth.RotatingFront.Rows.Join.end_poly
