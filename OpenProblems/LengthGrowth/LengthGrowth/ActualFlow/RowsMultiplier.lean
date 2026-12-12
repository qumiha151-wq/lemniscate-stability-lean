import LengthGrowth.ActualFlow.RowsPrimitive
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity

/-! Operator-valued pointwise multiplication on complex Lᵖ spaces. -/

open MeasureTheory Filter

noncomputable section

namespace LengthGrowth.RotatingFront.Rows

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- An essentially bounded, strongly measurable family of operators gives
a bounded linear map between the corresponding Lᵖ spaces. -/
theorem multiplier_ae {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p : ENNReal} [Fact (1 ≤ p)] {L : X → E →L[ℂ] F} {C : ℝ}
    (hc : AEStronglyMeasurable L μ) (hC : 0 ≤ C) (hb : ∀ᵐ s ∂μ, ‖L s‖ ≤ C) :
    ∃ T : Lp E p μ →L[ℂ] Lp F p μ, ‖T‖ ≤ C ∧
      ∀ f, ⇑(T f) =ᵐ[μ] fun s => L s (f s) := by
  have hev : Continuous (fun z : (E →L[ℂ] F) × E => z.1 z.2) :=
    continuous_fst.clm_apply continuous_snd
  have bound (f : Lp E p μ) : ∀ᵐ s ∂μ, ‖L s (f s)‖ ≤ C * ‖f s‖ := by
    filter_upwards [hb] with s hs
    exact (L s).le_of_opNorm_le hs (f s)
  have mem (f : Lp E p μ) : MemLp (fun s => L s (f s)) p μ :=
    (Lp.memLp f).of_le_mul
      (hev.comp_aestronglyMeasurable (hc.prodMk (Lp.memLp f).1)) (bound f)
  let A : Lp E p μ → Lp F p μ := fun f => (mem f).toLp _
  have he (f : Lp E p μ) : ⇑(A f) =ᵐ[μ] fun s => L s (f s) :=
    (mem f).coeFn_toLp
  let B : Lp E p μ →ₗ[ℂ] Lp F p μ :=
    { toFun := A
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [he (f + g), Lp.coeFn_add f g, Lp.coeFn_add (A f) (A g),
          he f, he g] with s hfg hs ha hf hg
        simp only [hfg, hs, ha, Pi.add_apply, hf, hg, map_add]
      map_smul' := by
        intro c f
        change A (c • f) = c • A f
        apply Lp.ext
        filter_upwards [he (c • f), Lp.coeFn_smul c f, Lp.coeFn_smul c (A f),
          he f] with s hcf hs ha hf
        simp only [hcf, hs, ha, Pi.smul_apply, hf, map_smul] }
  have hB (f : Lp E p μ) : ‖B f‖ ≤ C * ‖f‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [he f, bound f] with s hs h
    change ‖A f s‖ ≤ C * ‖f s‖
    rw [hs]
    exact h
  exact ⟨B.mkContinuous C hB, B.mkContinuous_norm_le hC hB, he⟩

/-- Uniformly bounded continuous operator families act on time L² with
the same bound. The formula is independent of the L² representatives. -/
theorem multiplier {L : ℝ → E →L[ℂ] F} {C : ℝ}
    (hc : Continuous L) (hC : 0 ≤ C) (hb : ∀ s, ‖L s‖ ≤ C) :
    ∃ T : Lp E 2 (volume : Measure ℝ) →L[ℂ] Lp F 2 (volume : Measure ℝ),
      ‖T‖ ≤ C ∧ ∀ f, ⇑(T f) =ᵐ[volume] fun s => L s (f s) :=
  multiplier_ae hc.aestronglyMeasurable hC (Eventually.of_forall hb)

end LengthGrowth.RotatingFront.Rows

#print axioms LengthGrowth.RotatingFront.Rows.multiplier

