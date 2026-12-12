import LengthGrowth.ActualFlow.ArcAddJet
import LengthGrowth.ActualFlow.ScaleBoundary
import LengthGrowth.ActualFlow.PassScale

/-! Spatial traces after rescaling both the moving reference and the
physical interval to the unit interval. The perturbation only has four
weak spatial derivatives. -/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ContDiff
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 800000

variable {a : Profile} {L b z : ℝ} {J : Fin 5 → ℝ → ℝ}

/-- Pullback of a primitive, using its integrable derivative rather than
assuming that the derivative is continuous. -/
theorem pass_scale_ac (hL : 1 ≤ L) {f g : ℝ → ℝ}
    (hf : AbsolutelyContinuousOnInterval f 0 L)
    (hd : ∀ᵐ x ∂endMeasure L, HasDerivAt f (g x) x) (hg : MemLp g 2 (endMeasure L)) :
    AbsolutelyContinuousOnInterval (fun z => f (L*z)) 0 1 := by
  have hi : IntervalIntegrable (fun z => g (L*z)) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      ((pass_scale_mem hL hg).integrable (by norm_num))
  have he (z : ℝ) (hz : z ∈ uIcc (0:ℝ) 1) :
      f (L*z) = (L * ∫ y in (0:ℝ)..z, g (L*y)) + f 0 := by
    rw [uIcc_of_le zero_le_one] at hz
    have h₀ : 0 ≤ L*z := mul_nonneg (zero_le_one.trans hL) hz.1
    have h₁ := mul_le_of_le_one_right (zero_le_one.trans hL) hz.2
    have hsub : uIcc 0 (L*z) ⊆ uIcc 0 L := by
      rw [uIcc_of_le h₀,uIcc_of_le (zero_le_one.trans hL)]
      exact Icc_subset_Icc_right h₁
    rw [← scaled_integral L z g, ← sub_eq_iff_eq_add, ← (hf.mono hsub).integral_deriv_eq_sub,
      intervalIntegral.integral_of_le h₀, intervalIntegral.integral_of_le h₀]
    apply integral_congr_ae
    filter_upwards [ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right h₁) le_rfl) hd]
      with x hx using hx.deriv
  have ha := (hi.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc).const_mul L
  rw [absolutelyContinuousOnInterval_iff] at ha ⊢
  intro ε hε
  obtain ⟨δ,hδ,h⟩ := ha ε hε
  refine ⟨δ,hδ,fun E hE hd => lt_of_eq_of_lt ?_ (h E hE hd)⟩
  apply Finset.sum_congr rfl
  intro i hi
  obtain ⟨hx,hy⟩ := hE.1 i hi
  rw [he _ hx,he _ hy,dist_add_right]

/-- Both terms are derivatives in the unit coordinate. Their dilation
factors differ because the perturbation is given on the reference interval. -/
def passJet (a : Profile) (L b : ℝ) (J : Fin 5 → ℝ → ℝ) (i : Fin 5) (z : ℝ) : ℝ :=
  (L+b)^i.val * iteratedDeriv i.val (truncated a (L+b)) ((L+b)*z) + L^i.val * J i (L*z)

theorem passJet_zero (a : Profile) (L b : ℝ) (J : Fin 5 → ℝ → ℝ) (z : ℝ) :
    passJet a L b J 0 z = truncated a (L+b) ((L+b)*z) + J 0 (L*z) := by
  simp [passJet]

private def cutColumn (a : Profile) (l : ℝ) (n : ℕ) (z : ℝ) :=
  l^n * iteratedDeriv n (truncated a l) (l*z)

private theorem cutColumn_deriv (a : Profile) (l : ℝ) (n : ℕ) (z : ℝ) :
    HasDerivAt (cutColumn a l n) (cutColumn a l (n+1) z) z := by
  have h := (contDiff_infty.mp (truncated_smooth a l) (n+1)).differentiable_iteratedDeriv n
    (by exact_mod_cast Nat.lt_succ_self n)
  apply (((h (l*z)).hasDerivAt.comp z ((hasDerivAt_id' z).const_mul l)).const_mul (l^n)).congr_deriv
  rw [cutColumn,iteratedDeriv_succ,pow_succ]
  ring

private theorem cutColumn_cont (a : Profile) (l : ℝ) (n : ℕ) :
    Continuous (cutColumn a l n) :=
  continuous_iff_continuousAt.mpr fun z => (cutColumn_deriv a l n z).continuousAt

private theorem cutColumn_ac (a : Profile) (l : ℝ) (n : ℕ) :
    AbsolutelyContinuousOnInterval (cutColumn a l n) 0 1 := by
  have hf : ContDiff ℝ 1 (cutColumn a l n) := by
    refine contDiff_one_iff_deriv.mpr ⟨fun z => (cutColumn_deriv a l n z).differentiableAt,?_⟩
    rw [show deriv (cutColumn a l n) = cutColumn a l (n+1) from
      funext fun z => (cutColumn_deriv a l n z).deriv]
    exact cutColumn_cont a l _
  exact hf.contDiffOn.absolutelyContinuousOnInterval

private theorem pass_cont (a : Profile) (L b : ℝ) (i : Fin 5) (hi : Continuous (J i)) :
    Continuous (passJet a L b J i) :=
  (cutColumn_cont a (L+b) i.val).add
    (continuous_const.mul (hi.comp (continuous_const.mul continuous_id)))

private theorem pass_diff (a : Profile) (b : ℝ) (i j : Fin 5) (hij : j.val = i.val+1)
    (hd : HasDerivAt (J i) (J j (L*z)) (L*z)) :
    HasDerivAt (passJet a L b J i) (passJet a L b J j z) z := by
  have hv : HasDerivAt (fun y => L^i.val * J i (L*y)) (L^(i.val+1)*J j (L*z)) z := by
    apply ((hd.comp z ((hasDerivAt_id' z).const_mul L)).const_mul (L^i.val)).congr_deriv
    rw [pow_succ]
    ring
  change HasDerivAt _ (cutColumn a (L+b) j.val z + L^j.val * J j (L*z)) z
  rw [hij]
  exact (cutColumn_deriv a (L+b) i.val z).add hv

private theorem pass_interior (hL : 1 ≤ L) (hz : z ∈ Ioo (0:ℝ) 1) : L*z ∈ Ioo 0 L :=
  ⟨mul_pos (zero_lt_one.trans_le hL) hz.1, mul_lt_of_lt_one_right (zero_lt_one.trans_le hL) hz.2⟩

theorem ReadSlice.pass_slice (h : ReadSlice L J) (ha : Matching.Front a)
    (hL : 2 ≤ L) (hb : |b| ≤ 1/2) : ReadSlice 1 (passJet a L b J) := by
  have hl : 1 ≤ L := by linarith
  refine ⟨pass_cont a L b 0 h.c₀, pass_cont a L b 1 h.c₁,
    pass_cont a L b 2 h.c₂, pass_cont a L b 3 h.c₃,
    fun z => pass_diff a b 0 1 rfl (h.d₀ (L*z)),
    fun z hz => pass_diff a b 1 2 rfl (h.d₁ _ (pass_interior hl hz)),
    fun z => pass_diff a b 2 3 rfl (h.d₂ (L*z)), ?_, ?_, ?_, ?_⟩
  · filter_upwards [pass_scale_ae hl h.d₃] with z hz using pass_diff a b 3 4 rfl hz
  · exact (cutColumn_ac a (L+b) 3).add ((pass_scale_ac hl h.ac h.d₃ h.mem).const_mul (L^3))
  · exact (read_mem (cutColumn_cont a (L+b) 4) 1).add ((pass_scale_mem hl h.mem).const_mul (L^4))
  · obtain ⟨k₀,k₂,k₁,k₃⟩ := mixed_truncated ha (show 1 ≤ L+b by linarith [(abs_le.mp hb).1])
    obtain ⟨h₀,h₂,h₁,h₃⟩ := h.boundary
    simp [passJet,k₀,k₂,k₁,k₃,h₀,h₂,h₁,h₃]

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.pass_scale_ac
#print axioms LengthGrowth.RotatingFront.Rows.Join.passJet_zero
#print axioms LengthGrowth.RotatingFront.Rows.Join.ReadSlice.pass_slice
