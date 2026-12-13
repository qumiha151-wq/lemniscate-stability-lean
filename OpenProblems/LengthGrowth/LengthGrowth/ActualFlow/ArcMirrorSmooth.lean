import LengthGrowth.ActualFlow.ArcMirror

/-! Glue all spatial derivatives at the reflection points. The proof
uses only derivatives within the original closed interval. -/

noncomputable section
open Set Filter
open scoped ContDiff
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 650000

private theorem arcMirror_glue {u v : ℝ → ℝ}
    (hu : ∀ z : ℝ, u (z+2) = -u z) (hv : ∀ z : ℝ, v (z+2) = -v z)
    (hl : ∀ z ∈ Icc (0:ℝ) 1, HasDerivWithinAt u (v z) (Icc 0 1) z)
    (hr : ∀ z ∈ Icc (1:ℝ) 2, HasDerivWithinAt u (v z) (Icc 1 2) z)
    (z : ℝ) (hz : z ∈ Ico (0:ℝ) 2) : HasDerivAt u (v z) z := by
  rcases hz.1.eq_or_lt with h|h
  · subst z
    have hx : (0:ℝ)+2 ∈ Icc (1:ℝ) 2 := by norm_num
    have hm : MapsTo (fun y : ℝ => y+2) (Icc (-1) 0) (Icc 1 2) := by
      rintro y ⟨ha,hb⟩
      constructor <;> dsimp <;> linarith
    have hd := ((hr _ hx).comp 0 ((hasDerivAt_id' (0:ℝ)).add_const 2).hasDerivWithinAt hm).neg
    rw [hv,mul_one,neg_neg] at hd
    have he : HasDerivWithinAt u (v 0) (Icc (-1) 0) 0 := by
      refine hd.congr (fun x _ => ?_) ?_ <;> simp only [Pi.neg_apply,Function.comp_apply,hu,neg_neg]
    have h₀ := he.union (hl 0 (left_mem_Icc.mpr zero_le_one))
    rw [Icc_union_Icc_eq_Icc (by norm_num) zero_le_one] at h₀
    exact h₀.hasDerivAt (Icc_mem_nhds (by norm_num) zero_lt_one)
  rcases lt_trichotomy z 1 with hx|hx|hx
  · exact (hl z ⟨h.le,hx.le⟩).hasDerivAt (Icc_mem_nhds h hx)
  · subst z
    have h₁ := (hl 1 (right_mem_Icc.mpr zero_le_one)).union (hr 1 (by norm_num))
    rw [Icc_union_Icc_eq_Icc zero_le_one (by norm_num)] at h₁
    exact h₁.hasDerivAt (Icc_mem_nhds zero_lt_one (by norm_num))
  · exact (hr z ⟨hx.le,hz.2.le⟩).hasDerivAt (Icc_mem_nhds hx hz.2)

/-- One differentiation flips the sign of the reflected half of each cell. -/
theorem arcMirror_deriv {f g : ℝ → ℝ} {n : ℕ}
    (hd : ∀ z ∈ Icc (0:ℝ) 1, HasDerivWithinAt f (g z) (Icc 0 1) z)
    (h₀ : Even n → f 0 = 0) (h₁ : Odd n → f 1 = 0)
    (k₀ : Even (n+1) → g 0 = 0) (k₁ : Odd (n+1) → g 1 = 0)
    (z : ℝ) : HasDerivAt (arcMirror n f) (arcMirror (n+1) g z) z := by
  have hl (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
      HasDerivWithinAt (arcMirror n f) (arcMirror (n+1) g x) (Icc 0 1) x := by
    rw [arcMirror_eq _ _ hx]
    exact (hd _ hx).congr_of_mem (fun _ hy => arcMirror_eq _ _ hy) hx
  have hr (x : ℝ) (hx : x ∈ Icc (1:ℝ) 2) :
      HasDerivWithinAt (arcMirror n f) (arcMirror (n+1) g x) (Icc 1 2) x := by
    have hm : MapsTo (fun y : ℝ => 2-y) (Icc 1 2) (Icc 0 1) := by
      rintro y ⟨ha,hb⟩
      constructor <;> dsimp <;> linarith
    have h := ((hd _ (hm hx)).comp x ((hasDerivAt_id' x).const_sub 2).hasDerivWithinAt
      hm).const_mul ((-1:ℝ)^n)
    apply HasDerivWithinAt.congr_deriv
      (h.congr_of_mem (fun _ hy => arcMirror_upper h₀ h₁ hy) hx)
    rw [arcMirror_upper k₀ k₁ hx,pow_succ]
    ring
  obtain ⟨k,hk⟩ := arcMirror_cell z
  have he (m : ℕ) (w : ℝ → ℝ) (x : ℝ) :
      arcMirror m w x = (-1:ℝ)^k * arcMirror m w (x-2*(k:ℝ)) := by
    rw [← arcMirror_shift,sub_add_cancel]
  have h := arcMirror_glue (arcMirror_two n f) (arcMirror_two (n+1) g) hl hr _ hk
  have hd' := (h.comp z ((hasDerivAt_id' z).sub_const (2*(k:ℝ)))).const_mul ((-1:ℝ)^k)
  rw [mul_one,← he] at hd'
  exact hd'.congr_of_eventuallyEq (Eventually.of_forall (he n f))

variable {F : ℕ → ℝ → ℝ}
  (hd : ∀ n z, z ∈ Icc (0:ℝ) 1 → HasDerivWithinAt (F n) (F (n+1) z) (Icc 0 1) z)
  (h₀ : ∀ n, Even n → F n 0 = 0) (h₁ : ∀ n, Odd n → F n 1 = 0)
include hd h₀ h₁

theorem arcReflect_jet (n : ℕ) :
    iteratedDeriv n (arcReflect (F 0)) = arcMirror n (F n) := by
  induction n with
  | zero => rw [iteratedDeriv_zero,arcReflect]
  | succ n ih =>
    rw [iteratedDeriv_succ,ih]
    exact funext fun z => (arcMirror_deriv (hd n) (h₀ n) (h₁ n) (h₀ _) (h₁ _) z).deriv

theorem arcReflect_smooth : ContDiff ℝ ∞ (arcReflect (F 0)) := by
  apply contDiff_of_differentiable_iteratedDeriv (n := (⊤ : ℕ∞))
  intro n _
  rw [arcReflect_jet hd h₀ h₁]
  exact fun z => (arcMirror_deriv (hd n) (h₀ n) (h₁ n) (h₀ _) (h₁ _) z).differentiableAt

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.arcMirror_deriv
#print axioms LengthGrowth.RotatingFront.Rows.Join.arcReflect_jet
#print axioms LengthGrowth.RotatingFront.Rows.Join.arcReflect_smooth

