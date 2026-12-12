import LengthGrowth.ActualFlow.JoinField
import LengthGrowth.ActualFlow.JoinSplit
import LengthGrowth.ActualFlow.JoinLeibniz
import LengthGrowth.ActualFlow.EdgeFull

/-! Multiplication by the moving spatial cutoff, acting on the continuous
three-component time trace. The path bound uses the maximum jet norm. -/

noncomputable section
open MeasureTheory Filter
namespace LengthGrowth.RotatingFront.Rows.Join

set_option maxHeartbeats 750000

structure Window (L : ℝ → ℝ) where
  W : ℝ → (Fin 3 → H) →L[ℂ] (Fin 3 → H)
  cont : ∀ f, Continuous (fun t => W t f)
  norm : ∀ t, ‖W t‖ ≤ 4 * bound
  formula : ∀ t f, ∀ᵐ x ∂half,
    W t f 0 x = cjet (L t) x 0 * f 0 x ∧
    W t f 1 x = cjet (L t) x 0 * f 1 x + cjet (L t) x 1 * f 0 x ∧
    W t f 2 x = cjet (L t) x 0 * f 2 x + 2 * cjet (L t) x 1 * f 1 x +
      cjet (L t) x 2 * f 0 x

private def winMap (A B C : H →L[ℂ] H) : (Fin 3 → H) →L[ℂ] (Fin 3 → H) :=
  let P : Fin 3 → (Fin 3 → H) →L[ℂ] H := fun i => ContinuousLinearMap.proj i
  ContinuousLinearMap.pi ![A.comp (P 0),
    A.comp (P 1) + B.comp (P 0),
    A.comp (P 2) + (B.comp (P 1) + B.comp (P 1)) + C.comp (P 0)]

private theorem win_bound (A B C : H →L[ℂ] H)
    (ha : ‖A‖ ≤ bound) (hb : ‖B‖ ≤ bound) (hc : ‖C‖ ≤ bound) :
    ‖winMap A B C‖ ≤ 4 * bound := by
  have h := bound_nonneg
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  have hn (T : H →L[ℂ] H) (ht : ‖T‖ ≤ bound) (i : Fin 3) :
      ‖T (f i)‖ ≤ bound * ‖f‖ :=
    (T.le_of_opNorm_le ht _).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm f i) h)
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  have hz : 0 ≤ bound * ‖f‖ := by positivity
  fin_cases i
  · change ‖A (f 0)‖ ≤ _
    linarith only [hn A ha 0,hz]
  · change ‖A (f 1) + B (f 0)‖ ≤ _
    refine (norm_add_le _ _).trans ?_
    linarith only [hn A ha 1,hn B hb 0,hz]
  · change ‖A (f 2) + (B (f 1) + B (f 1)) + C (f 0)‖ ≤ _
    refine (norm_add_le _ _).trans ((add_le_add
      ((norm_add_le _ _).trans (add_le_add (hn A ha 2)
        ((norm_add_le _ _).trans (add_le_add (hn B hb 1) (hn B hb 1))))) (hn C hc 0)).trans_eq ?_)
    ring

private theorem win_coeff {L : ℝ → ℝ} (hc : Continuous L) (hL : ∀ t, 1 ≤ L t)
    (n : ℕ) (hn : n ≤ 4) :
    ∃ A : ℝ → H →L[ℂ] H, (∀ f, Continuous (fun t => A t f)) ∧
      (∀ t, ‖A t‖ ≤ bound) ∧
      ∀ t f, ⇑(A t f) =ᵐ[half] fun x => cjet (L t) x n * f x := by
  refine coeff_family (fun t x => cjet (L t) x n) ?_ bound_nonneg ?_
  · exact Complex.continuous_ofReal.comp (cutoff_deriv_cont hc hL n)
  · intro t x
    rw [cjet, Complex.norm_real, Real.norm_eq_abs]
    exact (cutoff_bound (hL t) x hn).trans
      (div_le_self bound_nonneg (one_le_pow₀ (hL t)))

theorem window {L : ℝ → ℝ} (hc : Continuous L) (hL : ∀ t, 1 ≤ L t) :
    Nonempty (Window L) := by
  obtain ⟨A,ca,na,ea⟩ := win_coeff hc hL 0 (by decide)
  obtain ⟨B,cb,nb,eb⟩ := win_coeff hc hL 1 (by decide)
  obtain ⟨C,cc,nc,ec⟩ := win_coeff hc hL 2 (by decide)
  refine ⟨⟨fun t => winMap (A t) (B t) (C t), fun f => ?_,
    fun t => win_bound _ _ _ (na t) (nb t) (nc t), fun t f => ?_⟩⟩
  · apply continuous_pi
    intro i
    fin_cases i
    · exact ca (f 0)
    · exact (ca (f 1)).add (cb (f 0))
    · exact ((ca (f 2)).add ((cb (f 1)).add (cb (f 1)))).add (cc (f 0))
  · filter_upwards [ea t (f 0),ea t (f 1),ea t (f 2),eb t (f 0),eb t (f 1),ec t (f 0),
      Lp.coeFn_add (A t (f 1)) (B t (f 0)), Lp.coeFn_add (B t (f 1)) (B t (f 1)),
      Lp.coeFn_add (A t (f 2)) (B t (f 1) + B t (f 1)),
      Lp.coeFn_add (A t (f 2) + (B t (f 1) + B t (f 1))) (C t (f 0))]
      with x a₀ a₁ a₂ b₀ b₁ c₀ e₁ e₂ e₃ e₄
    refine ⟨a₀,?_,?_⟩
    · change (A t (f 1) + B t (f 0)) x = _
      rw [e₁,Pi.add_apply,a₁,b₀]
    · change (A t (f 2) + (B t (f 1) + B t (f 1)) + C t (f 0)) x = _
      rw [e₄,Pi.add_apply,e₃,Pi.add_apply,e₂,Pi.add_apply,a₂,b₁,c₀]
      ring

theorem Window.path {L : ℝ → ℝ} (b : Window L) {f : ℝ → Fin 3 → H} (hf : Continuous f) :
    Continuous (fun t => b.W t (f t)) :=
  (continuous_apply b.W b.cont b.norm).comp (continuous_id.prodMk hf)

theorem Window.jet {L : ℝ → ℝ} (b : Window L) {V : Submodule ℂ Jet}
    {p : Time V} {U : ℝ → Fin 3 → H} (hu : Edge.LowTrace p U) :
    ∀ᵐ t ∂volume, ∀ᵐ x ∂half, ∀ i : Fin 3,
      b.W t (U t) i x = cutJet (L t) x (fun j => (p t).val j x)
        (Fin.castLE (by decide : 3 ≤ 5) i) := by
  filter_upwards [hu.2] with t ht
  filter_upwards [b.formula t (U t)] with x hx
  rw [ht 0,ht 1,ht 2] at hx
  intro i
  fin_cases i
  · exact hx.1
  · exact hx.2.1
  · exact hx.2.2

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.window
#print axioms LengthGrowth.RotatingFront.Rows.Join.Window.path
#print axioms LengthGrowth.RotatingFront.Rows.Join.Window.jet
