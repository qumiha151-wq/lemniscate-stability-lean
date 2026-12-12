import LengthGrowth.ActualFlow.RowsPositive
import LengthGrowth.ActualFlow.RowsMultiplier
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Strongly continuous, uniformly bounded operator fields on the positive
time half-line, including pointwise spatial multiplication on H. -/

noncomputable section
open MeasureTheory Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join

set_option maxHeartbeats 800000

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- Strong continuity and a uniform norm bound give joint continuity of
evaluation. No continuity into the operator norm topology is required. -/
theorem continuous_apply (A : ℝ → X →L[ℂ] Y) (hc : ∀ x, Continuous (fun t => A t x))
    {C : ℝ} (hb : ∀ t, ‖A t‖ ≤ C) : Continuous (fun p : ℝ × X => A p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  have hzero : Tendsto (fun z : ℝ × X => C * ‖z.2 - p.2‖) (𝓝 p) (𝓝 0) := by
    simpa using! ((continuous_const (y := C)).mul
      (continuous_snd.sub (continuous_const (y := p.2))).norm).tendsto p
  have h1 : Tendsto (fun z : ℝ × X => A z.1 (z.2 - p.2)) (𝓝 p) (𝓝 0) :=
    squeeze_zero_norm (fun z => (A z.1).le_of_opNorm_le (hb z.1) _) hzero
  have h2 : Tendsto (fun z : ℝ × X => A z.1 p.2) (𝓝 p) (𝓝 (A p.1 p.2)) :=
    ((hc p.2).comp continuous_fst).tendsto p
  change Tendsto (fun z : ℝ × X => A z.1 z.2) (𝓝 p) (𝓝 (A p.1 p.2))
  simpa only [map_sub, sub_add_cancel, zero_add] using h1.add h2

/-- Strongly continuous fields act boundedly on positive-time L². -/
theorem family (A : ℝ → X →L[ℂ] Y) (hc : ∀ x, Continuous (fun t => A t x))
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ t, ‖A t‖ ≤ C) :
    ∃ T : Lp X 2 half →L[ℂ] Lp Y 2 half, ‖T‖ ≤ C ∧
      ∀ f, ⇑(T f) =ᵐ[half] fun t => A t (f t) := by
  have bound (f : Lp X 2 half) : ∀ᵐ t ∂half, ‖A t (f t)‖ ≤ C * ‖f t‖ :=
    Eventually.of_forall fun t => (A t).le_of_opNorm_le (hb t) (f t)
  have mem (f : Lp X 2 half) : MemLp (fun t => A t (f t)) 2 half :=
    (Lp.memLp f).of_le_mul ((continuous_apply A hc hb).comp_aestronglyMeasurable
      (continuous_id.aestronglyMeasurable.prodMk (Lp.memLp f).1)) (bound f)
  let U : Lp X 2 half → Lp Y 2 half := fun f => (mem f).toLp _
  have he (f : Lp X 2 half) : ⇑(U f) =ᵐ[half] fun t => A t (f t) := (mem f).coeFn_toLp
  let B : Lp X 2 half →ₗ[ℂ] Lp Y 2 half :=
    { toFun := U
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [he (f + g), Lp.coeFn_add f g, Lp.coeFn_add (U f) (U g),
          he f, he g] with t hfg ht hu hf hg
        simp only [hfg, ht, hu, Pi.add_apply, hf, hg, map_add]
      map_smul' := by
        intro c f
        change U (c • f) = c • U f
        apply Lp.ext
        filter_upwards [he (c • f), Lp.coeFn_smul c f, Lp.coeFn_smul c (U f),
          he f] with t hcf ht hu hf
        simp only [hcf, ht, hu, Pi.smul_apply, hf, map_smul] }
  have hB (f : Lp X 2 half) : ‖B f‖ ≤ C * ‖f‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [he f, bound f] with t ht h
    change ‖U f t‖ ≤ C * ‖f t‖
    rw [ht]
    exact h
  exact ⟨B.mkContinuous C hB, B.mkContinuous_norm_le hC hB, he⟩

/-- Scalar coefficients on the spatial half-line act on H. -/
theorem coeff (b : ℝ → ℂ) (hc : Continuous b) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ x, ‖b x‖ ≤ C) :
    ∃ T : H →L[ℂ] H, ‖T‖ ≤ C ∧ ∀ f : H, ⇑(T f) =ᵐ[half] fun x => b x * f x := by
  let A (x : ℝ) : ℂ →L[ℂ] ℂ := b x • ContinuousLinearMap.id ℂ ℂ
  have ha (z : ℂ) : Continuous (fun x => A x z) := hc.mul continuous_const
  have ha' (x : ℝ) : ‖A x‖ ≤ C := by
    apply (A x).opNorm_le_bound hC
    intro z
    change ‖b x * z‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg z)
  exact family A ha hC ha'

private theorem square_integral (f : H) : ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂half := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

/-- A jointly continuous, uniformly bounded coefficient gives a strongly
continuous family of multiplication operators. Uniform continuity in the
spatial variable is not required. -/
theorem coeff_family (b : ℝ → ℝ → ℂ) (hc : Continuous (Function.uncurry b))
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ t x, ‖b t x‖ ≤ C) :
    ∃ A : ℝ → H →L[ℂ] H, (∀ f, Continuous (fun t => A t f)) ∧
      (∀ t, ‖A t‖ ≤ C) ∧ ∀ t f, ⇑(A t f) =ᵐ[half] fun x => b t x * f x := by
  choose A hA he using fun t => coeff (b t) (hc.uncurry_left t) hC (hb t)
  refine ⟨A, fun f => ?_, hA, he⟩
  apply continuous_iff_continuousAt.mpr
  intro s
  let G (t x : ℝ) : ℝ := ‖(b t x - b s x) * f x‖ ^ 2
  have hg (t : ℝ) : AEStronglyMeasurable (G t) half :=
    (((hc.uncurry_left t).sub (hc.uncurry_left s)).aestronglyMeasurable.mul
      (Lp.memLp f).1).norm.pow 2
  have hi : Integrable (fun x => (2 * C) ^ 2 * ‖f x‖ ^ 2) half :=
    ((memLp_two_iff_integrable_sq_norm (Lp.memLp f).1).mp (Lp.memLp f)).const_mul _
  have bound (t : ℝ) : ∀ᵐ x ∂half, ‖G t x‖ ≤ (2 * C) ^ 2 * ‖f x‖ ^ 2 := by
    filter_upwards with x
    dsimp only [G]
    rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hb t x) (hb s x))
  have ht : ∀ᵐ x ∂half, Continuous (fun t => G t x) := by
    filter_upwards with x
    exact (((hc.uncurry_right x).sub continuous_const).mul continuous_const).norm.pow 2
  have hcont := continuous_of_dominated hg bound hi ht
  have eq (t : ℝ) : dist (A t f) (A s f) ^ 2 = ∫ x, G t x ∂half := by
    rw [dist_eq_norm, square_integral]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (A t f) (A s f), he t f, he s f] with x hs h1 h2
    simp only [hs, Pi.sub_apply, h1, h2, G, sub_mul]
  have hsq : Continuous (fun t => dist (A t f) (A s f) ^ 2) := by
    simp_rw [eq]
    exact hcont
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa only [Real.sqrt_sq dist_nonneg, dist_self, Real.sqrt_sq (le_refl (0 : ℝ))] using hsq.sqrt.tendsto s

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.family
#print axioms LengthGrowth.RotatingFront.Rows.Join.coeff
#print axioms LengthGrowth.RotatingFront.Rows.Join.coeff_family

