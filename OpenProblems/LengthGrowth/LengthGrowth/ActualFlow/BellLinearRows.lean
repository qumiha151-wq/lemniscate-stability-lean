import LengthGrowth.ActualFlow.BellLinearPair

/-! Bounds for the local rows and the dilated kernel. Retaining decay
in the outer coordinate makes the integral estimate independent of L. -/

noncomputable section
open MeasureTheory Set
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000

variable {a : Profile}

theorem bell_row (h : Matching.Front a) (i : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ {L b c x : ℝ}, 1 ≤ L → |b| ≤ 1/2 → |c| ≤ 1/2 → x ∈ Icc 0 L →
      BellPair |b-c| A (row a i (stretch L b*x)) (row a i (stretch L c*x)) := by
  obtain ⟨hr,hd⟩ := row_regular h i
  obtain ⟨C,hC,_,hc⟩ := scale_coeff hr hd
  obtain ⟨B,hB⟩ := hd 0
  simp only [iteratedDeriv_zero] at hB
  refine ⟨C+|B|,by positivity,?_⟩
  intro L b c x hL hb hc' hx
  have hy {t : ℝ} (ht : |t| ≤ 1/2) : |row a i (stretch L t*x)| ≤ C+|B| := by
    have hs := (stretch_maps hL ht hx).1
    refine (hB _ hs).trans ?_
    have he : Real.exp (-(1/8)*(stretch L t*x)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith)
    exact (mul_le_mul (le_abs_self B) he (Real.exp_pos _).le (abs_nonneg B)).trans
      (by linarith)
  refine ⟨hy hb,hy hc',?_⟩
  have hi := hc hL hb hc' hx 0 (by decide)
  simp only [pow_zero,one_mul] at hi
  exact (hi.trans (mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.mpr (by linarith [hx.1])))).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg B)) (abs_nonneg _))

theorem bell_dilated (h : Matching.Front a) :
    ∃ A : ℝ, 0 < A ∧ ∀ {L b c x y : ℝ}, 1 ≤ L → |b| ≤ 1/2 → |c| ≤ 1/2 →
      x ∈ Icc 0 L → y ∈ Icc 0 x →
      BellPair |b-c| (A*Real.exp (-(1/16)*x)) (dilatedKernel a L b x y)
        (dilatedKernel a L c x y) := by
  obtain ⟨B,hB,hk⟩ := smoothKernel_decay h
  obtain ⟨C,hC,hl⟩ := scale_kernel_lip h
  let A := 2*B+C+1
  have ha : 0 < A := by unfold A; positivity
  refine ⟨A,ha,?_⟩
  intro L b c x y hL hb hc hx hy
  have he {t : ℝ} (ht : |t| ≤ 1/2) :
      |dilatedKernel a L t x y| ≤ A * Real.exp (-(1/16)*x) := by
    have hs := stretch_pos hL ht
    have hd := hk _ _ (mul_nonneg hs.le hx.1) (mul_nonneg hs.le hy.1)
    have hv : Real.exp (-(1/8)*(stretch L t*x)) ≤ Real.exp (-(1/16)*x) :=
      Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_right (stretch_ge hL ht) hx.1])
    have ht' : |stretch L t| ≤ 2 := by rw [abs_of_pos hs]; linarith [stretch_le hL ht]
    rw [dilatedKernel,abs_mul]
    refine (mul_le_mul ht' (hd.trans (mul_le_mul_of_nonneg_left hv hB)) (abs_nonneg _)
      (by norm_num)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by unfold A; linarith) (Real.exp_pos _).le
  refine ⟨he hb,he hc, (hl hL hb hc hx hy).trans ?_⟩
  rw [mul_right_comm C]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by unfold A; linarith) (Real.exp_pos _).le) (abs_nonneg _)

theorem bell_kernel_integral {A B δ x : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hδ : 0 ≤ δ) (hx : 0 ≤ x) {J K f g : ℝ → ℝ}
    (hJ : Continuous J) (hK : Continuous K) (hf : Continuous f) (hg : Continuous g)
    (hk : ∀ y ∈ Icc 0 x, BellPair δ (A*Real.exp (-(1/16)*x)) (J y) (K y))
    (hu : ∀ y ∈ Icc 0 x, BellPair δ B (f y) (g y)) :
    BellPair δ (32*A*B) (∫ y in (0:ℝ)..x, J y * f y) (∫ y in (0:ℝ)..x, K y * g y) := by
  have hd : x * Real.exp (-(1/16)*x) ≤ 16 := by
    rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    linarith [Real.add_one_le_exp (1/16*x)]
  apply (BellPair.integral (f := fun y => J y * f y) (g := fun y => K y * g y) hx
    (hJ.mul hf) (hK.mul hg) (fun y hy => (hk y hy).mul (hu y hy))).mono hδ
  linarith only [mul_le_mul_of_nonneg_right hd (mul_nonneg hA hB)]

#print axioms bell_row
#print axioms bell_dilated
#print axioms bell_kernel_integral
end LengthGrowth.RotatingFront.Rows.Join
