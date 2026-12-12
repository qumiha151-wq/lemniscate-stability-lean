import LengthGrowth.ActualFlow.ReadGapFamily

/-! The affine gap is linear in the spatial slice almost everywhere.
This uses the actual derivative representatives on the open interval,
including the weak fourth derivative. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 850000

variable {L b : ℝ} {U V : Fin 5 → ℝ → ℝ} {a : Profile}

theorem ReadSlice.sub (h : ReadSlice L U) (k : ReadSlice L V) :
    ReadSlice L (U-V) := by
  refine ⟨h.c₀.sub k.c₀,h.c₁.sub k.c₁,h.c₂.sub k.c₂,h.c₃.sub k.c₃,
    fun x => (h.d₀ x).sub (k.d₀ x),fun x hx => (h.d₁ x hx).sub (k.d₁ x hx),
    fun x => (h.d₂ x).sub (k.d₂ x),?_,h.ac.sub k.ac,h.mem.sub k.mem,?_⟩
  · filter_upwards [h.d₃,k.d₃] with x hx hy using hx.sub hy
  obtain ⟨h₀,h₂,h₁,h₃⟩ := h.boundary
  obtain ⟨k₀,k₂,k₁,k₃⟩ := k.boundary
  simp only [Pi.sub_apply,h₀,h₂,h₁,h₃,k₀,k₂,k₁,k₃,sub_zero,and_self]

theorem ReadSlice.identify (h : ReadSlice L U) :
    ∀ᵐ x ∂endMeasure L, ∀ i : Fin 5, U i x = iteratedDeriv i.val (U 0) x := by
  have h₁ : iteratedDeriv 1 (U 0) = U 1 := by
    rw [iteratedDeriv_one]
    exact funext fun x => (h.d₀ x).deriv
  have h₂ : EqOn (iteratedDeriv 2 (U 0)) (U 2) (Ioo 0 L) := by
    change EqOn (iteratedDeriv (1+1) (U 0)) _ _
    rw [iteratedDeriv_succ,h₁]
    exact fun x hx => (h.d₁ x hx).deriv
  have h₃ : EqOn (iteratedDeriv 3 (U 0)) (U 3) (Ioo 0 L) := by
    intro x hx
    have he : iteratedDeriv 2 (U 0) =ᶠ[𝓝 x] U 2 :=
      by filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy using h₂ hy
    rw [show (3:ℕ) = 2+1 from rfl,iteratedDeriv_succ,he.deriv_eq]
    exact (h.d₂ x).deriv
  have hi : ∀ᵐ x ∂endMeasure L, x ∈ Ioo 0 L := by
    rw [endMeasure, ← restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [hi,h.d₃] with x hx hd
  have h₄ : iteratedDeriv 4 (U 0) x = U 4 x := by
    have he : iteratedDeriv 3 (U 0) =ᶠ[𝓝 x] U 3 :=
      by filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy using h₃ hy
    change iteratedDeriv (3+1) (U 0) x = U 4 x
    rw [iteratedDeriv_succ,he.deriv_eq]
    exact hd.deriv
  intro i
  fin_cases i
  · change U 0 x = iteratedDeriv 0 (U 0) x
    rw [iteratedDeriv_zero]
  · exact (congrFun h₁ x).symm
  · exact (h₂ hx).symm
  · exact (h₃ hx).symm
  · exact h₄.symm

private theorem lower_action_sub {x : ℝ} {u v : ℝ → ℝ}
    (hu : Continuous u) (hv : Continuous v) (d : ℕ → ℝ)
    {J : ℝ → ℝ} (hJ : Continuous J)
    (h₁ : deriv (u-v) x = deriv u x - deriv v x)
    (h₂ : iteratedDeriv 2 (u-v) x = iteratedDeriv 2 u x - iteratedDeriv 2 v x) :
    lowerAction d J (u-v) x = lowerAction d J u x - lowerAction d J v x := by
  unfold lowerAction
  have he : (∫ y in (0:ℝ)..x, J y * (u-v) y) =
      (∫ y in (0:ℝ)..x, J y * u y) - ∫ y in (0:ℝ)..x, J y * v y := by
    simp only [Pi.sub_apply,mul_sub]
    exact intervalIntegral.integral_sub ((hJ.mul hu).intervalIntegrable 0 x)
      ((hJ.mul hv).intervalIntegrable 0 x)
  rw [h₁,h₂,he,Pi.sub_apply]
  ring

theorem ReadSlice.gap_sub (h : ReadSlice L U) (k : ReadSlice L V)
    (ha : Matching.Front a) (hL : 1 ≤ L) (hb : |b| ≤ 1/2) :
    scaleGap a L b (U 0 - V 0) =ᵐ[endMeasure L]
      scaleGap a L b (U 0) - scaleGap a L b (V 0) := by
  filter_upwards [h.identify,k.identify,(h.sub k).identify,ae_restrict_mem measurableSet_Ioc]
    with x hu hv hw hx
  have hdiff (i : Fin 5) : iteratedDeriv i.val (U 0 - V 0) x =
      iteratedDeriv i.val (U 0) x - iteratedDeriv i.val (V 0) x := by
    rw [← hu i, ← hv i]
    exact (hw i).symm
  have h₁ : iteratedDeriv 1 (U 0 - V 0) x =
      iteratedDeriv 1 (U 0) x - iteratedDeriv 1 (V 0) x := hdiff 1
  simp only [iteratedDeriv_one] at h₁
  have h₂ : iteratedDeriv 2 (U 0 - V 0) x =
      iteratedDeriv 2 (U 0) x - iteratedDeriv 2 (V 0) x := hdiff 2
  have h₄ : iteratedDeriv 4 (U 0 - V 0) x =
      iteratedDeriv 4 (U 0) x - iteratedDeriv 4 (V 0) x := hdiff 4
  rw [Pi.sub_apply,gap_formula_any ha hL hb _ hx.1.le,
    gap_formula_any ha hL hb (U 0) hx.1.le,gap_formula_any ha hL hb (V 0) hx.1.le]
  unfold scaledLower cutLower highChange
  rw [lower_action_sub h.c₀ k.c₀ _ (dilatedKernel_cont a L b x) h₁ h₂,
    lower_action_sub h.c₀ k.c₀ _ (J := fun r => core L x * smoothKernel a x r)
      (continuous_const.mul (smoothKernel_cont a x)) h₁ h₂,
    h₁,h₂,h₄]
  ring

theorem LocalControl.square_slice_diff {C : ℝ} (H : LocalControl a C)
    (ha : Matching.Front a) (hL : 1 ≤ L) (hb : |b| ≤ 1/2)
    (h : ReadSlice L U) (k : ReadSlice L V)
    (hm : ∀ i, MemLp (U i) 2 (endMeasure L)) (hn : ∀ i, MemLp (V i) 2 (endMeasure L)) :
    MemLp (scaleGap a L b (U 0) - scaleGap a L b (V 0)) 2 (endMeasure L) ∧
    (∫ x in Ioc (0:ℝ) L, (scaleGap a L b (U 0) x - scaleGap a L b (V 0) x)^2) ≤
      100 * (gapConstant a C)^2 * (nearScale L b)^2 *
        ∑ i : Fin 5, (endNorm L (U i - V i))^2 := by
  have hh := h.sub k
  have he := h.gap_sub k ha hL hb
  obtain ⟨hi,hq⟩ := H.square_jet ha hL hb hh.c₀ (U := U-V)
    (fun i => (hm i).sub (hn i)) hh.identify
  refine ⟨hi.ae_eq he, le_trans (le_of_eq (integral_congr_ae ?_)) hq⟩
  filter_upwards [he] with x hx using congrArg (fun y : ℝ => y^2) hx.symm

#print axioms LocalControl.square_slice_diff
#print axioms ReadSlice.sub
#print axioms ReadSlice.identify
#print axioms ReadSlice.gap_sub

end LengthGrowth.RotatingFront.Rows.Join
