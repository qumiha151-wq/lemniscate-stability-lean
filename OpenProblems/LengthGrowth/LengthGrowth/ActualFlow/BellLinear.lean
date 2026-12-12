import LengthGrowth.ActualFlow.BellLinearRows
import LengthGrowth.ActualFlow.BellTail

/-! The linearized cutoff error and its change under a shift of the
endpoint. Exponential localization of the integral kernel absorbs even
the extra length factor of the elementary integral bound. -/

noncomputable section
open MeasureTheory Set
namespace LengthGrowth.RotatingFront.Rows.Join
open Quarter
set_option maxHeartbeats 900000

variable {a : Profile} {L b c x : ℝ}

theorem bell_linear_formula (h : Matching.Front a) (hL : 1 ≤ L)
    (hb : |b| ≤ 1/2) (hx : 0 ≤ x) :
    linearized a.k (truncated a (L+b) - a.k) (stretch L b*x) =
      (row a 2 (stretch L b*x) * tailRow a L b 2 x +
       row a 1 (stretch L b*x) * tailRow a L b 1 x +
       row a 0 (stretch L b*x) * tailRow a L b 0 x +
       ∫ y in (0:ℝ)..x, dilatedKernel a L b x y * tailRow a L b 0 y) +
      (-tailRow a L b 4 x - 5/2 * tailRow a L b 2 x -
       2 * tailRow a L b 0 x - a.w * tailRow a L b 1 x) := by
  let f := truncated a (L+b) - a.k
  have he := lower_exact h f (mul_nonneg (stretch_pos hL hb).le hx)
  rw [sub_eq_iff_eq_add] at he
  unfold f at he
  rw [he,lowerAction,scaled_integral (stretch L b) x]
  simp only [dilatedKernel,tailRow,farOperator,iteratedDeriv_succ,iteratedDeriv_zero]
  simp_rw [mul_assoc (stretch L b)]
  rw [intervalIntegral.integral_const_mul]

private theorem tail_zero_cont (a : Profile) (L b : ℝ) : Continuous (tailRow a L b 0) := by
  have h := ((truncated_smooth a (L+b)).continuous.sub a.smooth.1.continuous).comp
    ((continuous_const (y := stretch L b)).mul continuous_id')
  unfold tailRow
  rw [iteratedDeriv_zero]
  exact h

theorem bell_linear_sharp (h : Matching.Front a) :
    ∃ C : ℝ, 0 < C ∧ ∀ {L b c : ℝ}, 2 ≤ L → |b| ≤ 1/2 → |c| ≤ 1/2 →
      ∀ x ∈ Icc 0 L,
        |linearized a.k (truncated a (L+b)-a.k) (stretch L b*x)| ≤
          C * Real.exp (-(1/64)*L) ∧
        |linearized a.k (truncated a (L+b)-a.k) (stretch L b*x) -
          linearized a.k (truncated a (L+c)-a.k) (stretch L c*x)| ≤
          C * Real.exp (-(1/64)*L) * |b-c| := by
  obtain ⟨M,hM,hm⟩ := bell_tail h
  obtain ⟨A,hA,ha⟩ := bell_dilated h
  obtain ⟨D₀,hd₀,h₀⟩ := bell_row h 0
  obtain ⟨D₁,hd₁,h₁⟩ := bell_row h 1
  obtain ⟨D₂,hd₂,h₂⟩ := bell_row h 2
  let C := (2*D₂+2*D₁+2*D₀+32*A+1 + |(5:ℝ)/2| + |(2:ℝ)| + |a.w|) * M
  refine ⟨C,by unfold C; positivity,?_⟩
  intro L b c hL hb hc x hx
  have hl : 1 ≤ L := by linarith
  let B := M * Real.exp (-(1/64)*L)
  have ht (j : ℕ) (hj : j ≤ 4) (y : ℝ) (hy : y ∈ Icc 0 L) :
      BellPair |b-c| B (tailRow a L b j y) (tailRow a L c j y) :=
    ⟨(hm hL hb hc j hj y hy).1,(hm hL hc hb j hj y hy).1,(hm hL hb hc j hj y hy).2⟩
  have hz := bell_kernel_integral hA.le (by unfold B; positivity : 0 ≤ B)
    (abs_nonneg (b-c)) hx.1 (dilatedKernel_cont a L b x) (dilatedKernel_cont a L c x)
    (tail_zero_cont a L b) (tail_zero_cont a L c) (fun _ hy => ha hl hb hc hx hy)
    (fun y hy => ht 0 (by decide) y ⟨hy.1,hy.2.trans hx.2⟩)
  have ht₀ := ht 0 (by decide) x hx
  have ht₁ := ht 1 (by decide) x hx
  have ht₂ := ht 2 (by decide) x hx
  have ht₄ := ht 4 le_rfl x hx
  have hr := ((((h₂ hl hb hc hx).mul ht₂).add ((h₁ hl hb hc hx).mul ht₁)).add
    ((h₀ hl hb hc hx).mul ht₀)).add hz
  have hf := ((ht₄.neg.sub (ht₂.scale (5/2))).sub (ht₀.scale 2)).sub (ht₁.scale a.w)
  have he := (hr.add hf).mono (abs_nonneg _) (B := C * Real.exp (-(1/64)*L))
    (le_of_eq (by unfold B C; ring))
  rw [bell_linear_formula h hl hb hx.1,bell_linear_formula h hl hc hx.1]
  exact ⟨he.left,he.diff⟩

theorem bell_linear (h : Matching.Front a) :
    ∃ C : ℝ, 0 < C ∧ ∀ {L b c : ℝ}, 2 ≤ L → |b| ≤ 1/2 → |c| ≤ 1/2 →
      ∀ x ∈ Icc 0 L,
        |linearized a.k (truncated a (L+b)-a.k) (stretch L b*x)| ≤
          C * (1+L) * Real.exp (-(1/64)*L) ∧
        |linearized a.k (truncated a (L+b)-a.k) (stretch L b*x) -
          linearized a.k (truncated a (L+c)-a.k) (stretch L c*x)| ≤
          C * (1+L) * Real.exp (-(1/64)*L) * |b-c| := by
  obtain ⟨C,hC,hb⟩ := bell_linear_sharp h
  refine ⟨C,hC,?_⟩
  intro L b c hL hp hq x hx
  have he := hb hL hp hq x hx
  have ht : C * Real.exp (-(1/64)*L) ≤ C * (1+L) * Real.exp (-(1/64)*L) :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC.le (by linarith)) (Real.exp_pos _).le
  exact ⟨he.1.trans ht,he.2.trans (mul_le_mul_of_nonneg_right ht (abs_nonneg _))⟩

#print axioms bell_linear_formula
#print axioms bell_linear_sharp
#print axioms bell_linear
end LengthGrowth.RotatingFront.Rows.Join
