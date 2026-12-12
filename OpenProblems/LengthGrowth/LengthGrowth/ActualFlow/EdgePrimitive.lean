import LengthGrowth.ActualFlow.RowsWeak
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Integral.Prod

/-! Recover a continuous primitive of a Banach-valued distributional
derivative. All uses of Fubini take place on a bounded square. -/

noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff
namespace LengthGrowth.RotatingFront.Rows.Edge

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

private theorem triangle_smul {a b : ℝ} {ψ : ℝ → ℝ} {v : ℝ → X}
    (hψ : Integrable ψ (volume.restrict (Ioc a b)))
    (hv : Integrable v (volume.restrict (Ioc a b))) :
    (∫ x in Ioc a b, ψ x • (∫ y in Ioc a x, v y)) =
      ∫ y in Ioc a b, (∫ x in Ioc y b, ψ x) • v y := by
  let μ : Measure ℝ := volume.restrict (Ioc a b)
  let F (x y : ℝ) := if y < x then ψ x • v y else 0
  have hi : Integrable (Function.uncurry F) (μ.prod μ) := by
    exact (hψ.smul_prod hv).indicator
      (show MeasurableSet {z : ℝ × ℝ | z.2 < z.1} from
        measurableSet_lt measurable_snd measurable_fst)
  calc
    _ = ∫ x, ∫ y, F x y ∂μ ∂μ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      have eq : Iio x ∩ Ioc a b = Ioo a x := by
        ext y
        exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.le.trans hx.2⟩⟩
      have fd : F x = (Iio x).indicator (fun y => ψ x • v y) := by
        funext y
        simp only [F, indicator, mem_Iio]
      rw [fd, integral_indicator measurableSet_Iio, show μ = volume.restrict (Ioc a b) from rfl,
        Measure.restrict_restrict measurableSet_Iio, eq, integral_smul, integral_Ioc_eq_integral_Ioo]
    _ = ∫ y, ∫ x, F x y ∂μ ∂μ := integral_integral_swap hi
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      have eq : Ioi y ∩ Ioc a b = Ioc y b := by
        ext x
        exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hy.1.trans h.1, h.2⟩⟩
      have fd : (fun x => F x y) = (Ioi y).indicator (fun x => ψ x • v y) := by
        funext x
        simp only [F, indicator, mem_Ioi]
      rw [fd, integral_indicator measurableSet_Ioi, show μ = volume.restrict (Ioc a b) from rfl,
        Measure.restrict_restrict measurableSet_Ioi, eq, integral_smul_const]

private theorem smooth_primitive {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (a : ℝ) :
    ContDiff ℝ ∞ (fun x => ∫ r in a..x, ψ r) ∧
    deriv (fun x => ∫ r in a..x, ψ r) = ψ := by
  have h (x : ℝ) : HasDerivAt (fun t => ∫ r in a..t, ψ r) (ψ x) x :=
    intervalIntegral.integral_hasDerivAt_right (hψ.continuous.intervalIntegrable a x)
      hψ.continuous.stronglyMeasurable.stronglyMeasurableAtFilter hψ.continuous.continuousAt
  have hd : deriv (fun x => ∫ r in a..x, ψ r) = ψ := funext fun x => (h x).deriv
  exact ⟨contDiff_infty_iff_deriv.mpr ⟨fun x => (h x).differentiableAt, by rwa [hd]⟩, hd⟩

private theorem primitive_support {ψ : ℝ → ℝ} {a b : ℝ}
    (hs : Function.support ψ ⊆ Ioc a b) (h₀ : ∫ x, ψ x = 0) :
    Function.support (fun x => ∫ r in a..x, ψ r) ⊆ Ioc a b := by
  intro x hx
  constructor
  · by_contra! h
    apply hx
    dsimp only
    rw [intervalIntegral.integral_symm]
    have he : (∫ r in x..a, ψ r) = 0 := by
      apply intervalIntegral.integral_zero_ae
      rw [uIoc_of_le h]
      exact Eventually.of_forall fun r hr => by
        by_contra hn
        exact (not_lt.mpr hr.2) (hs hn).1
    rw [he, neg_zero]
  · by_contra! h
    have ht : Function.support ψ ⊆ Ioc a x :=
      fun r hr => ⟨(hs hr).1, (hs hr).2.trans h.le⟩
    exact hx ((intervalIntegral.integral_eq_integral_of_support_subset ht).trans h₀)


private theorem zero_mean_pairing {u v V : ℝ → X}
    (hu : LocallyIntegrable u volume) (hv : LocallyIntegrable v volume) (hc : Continuous V)
    (hV : ∀ s t, V t - V s = ∫ r in s..t, v r)
    (h : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ t, deriv φ t • u t) = -(∫ t, φ t • v t))
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hs : HasCompactSupport ψ) (h₀ : ∫ t, ψ t = 0) :
    (∫ t, ψ t • (u t - V t)) = 0 := by
  obtain ⟨lo, hlo⟩ := hs.isCompact.bddBelow
  obtain ⟨hi, hhi⟩ := hs.isCompact.bddAbove
  let a := lo - 1
  let b := hi
  have sub : Function.support ψ ⊆ Ioc a b := by
    intro x hx
    have he := subset_tsupport ψ hx
    exact ⟨lt_of_lt_of_le (sub_lt_self _ zero_lt_one) (hlo he), hhi he⟩
  let Φ := fun x => ∫ r in a..x, ψ r
  have subΦ : Function.support Φ ⊆ Ioc a b := primitive_support sub h₀
  have hsΦ : HasCompactSupport Φ :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc (subΦ.trans Ioc_subset_Icc_self)
  obtain ⟨hΦ, hd⟩ := smooth_primitive hψ a
  have test := h Φ hΦ hsΦ
  change deriv Φ = ψ at hd
  rw [hd] at test
  have iψ : Integrable ψ volume := hψ.continuous.integrable_of_hasCompactSupport hs
  have iv : IntegrableOn v (Ioc a b) volume :=
    (hv.integrableOn_isCompact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have iV := (show LocallyIntegrable V volume from hc.locallyIntegrable).integrable_smul_left_of_hasCompactSupport hψ.continuous hs
  have iu := hu.integrable_smul_left_of_hasCompactSupport hψ.continuous hs
  simp_rw [smul_sub]
  rw [integral_sub iu iV, sub_eq_zero, test]
  symm
  have eh : (∫ t in Ioc a b, ψ t) = 0 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      by_contra hn
      exact hx (sub hn)), h₀]
  have ha : (∫ x in Ioc a b, ψ x • (∫ y in Ioc a x, v y)) = ∫ t, ψ t • V t := by
    calc
      _ = ∫ x in Ioc a b, ψ x • V x - ψ x • V a := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        rw [← intervalIntegral.integral_of_le hx.1.le, ← hV, smul_sub]
      _ = _ := by
        rw [integral_sub iV.integrableOn (iψ.integrableOn.smul_const _),
          integral_smul_const, eh, zero_smul, sub_zero]
        exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
          have he : ψ x = 0 := by
            by_contra hn
            exact hx (sub hn)
          rw [he, zero_smul]
  have hb : (∫ y in Ioc a b, (∫ x in Ioc y b, ψ x) • v y) = -(∫ y, Φ y • v y) := by
    rw [← integral_neg]
    have eq : ∀ y, y ∉ Ioc a b → -(Φ y • v y) = 0 := by
      intro y hy
      have he : Φ y = 0 := by
        by_contra hn
        exact hy (subΦ hn)
      rw [he, zero_smul, neg_zero]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero eq]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    have e : (∫ x in y..b, ψ x) = -Φ y := by
      apply eq_neg_of_add_eq_zero_right
      rw [show Φ y = ∫ x in a..y, ψ x from rfl,
        intervalIntegral.integral_add_adjacent_intervals (iψ.intervalIntegrable ..)
          (iψ.intervalIntegrable ..), intervalIntegral.integral_eq_integral_of_support_subset sub]
      exact h₀
    rw [← intervalIntegral.integral_of_le hy.2, e, neg_smul]
  exact ha.symm.trans ((triangle_smul iψ.integrableOn iv).trans hb)


/-- Subtracting a fixed unit-mass test turns an arbitrary test into a
zero-mean one. Vanishing against those tests forces a constant. -/
private theorem constant_of_zero_pairing {W : ℝ → X} (hW : LocallyIntegrable W volume)
    (h : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → (∫ x, ψ x) = 0 →
      (∫ t, ψ t • W t) = 0) : ∃ c : X, W =ᵐ[volume] fun _ => c := by
  let b : ContDiffBump (0:ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let ρ := b.normed volume
  have hρ : ContDiff ℝ ∞ ρ := b.contDiff_normed
  have cρ : HasCompactSupport ρ := b.hasCompactSupport_normed
  have iρ : Integrable ρ volume := hρ.continuous.integrable_of_hasCompactSupport cρ
  have mρ : (∫ x, ρ x) = 1 := b.integral_normed
  let c := ∫ t, ρ t • W t
  refine ⟨c, ae_eq_of_integral_contDiff_smul_eq hW (locallyIntegrable_const c) ?_⟩
  intro φ hφ hc
  let m := ∫ x, φ x
  let ψ := fun x => φ x - m * ρ x
  have hψ : ContDiff ℝ ∞ ψ := hφ.sub (contDiff_const.mul hρ)
  have cψ : HasCompactSupport ψ := by
    rw [hasCompactSupport_iff_eventuallyEq] at hc cρ ⊢
    filter_upwards [hc, cρ] with x hx hy
    simp [ψ, hx, hy]
  have iφ : Integrable φ volume := hφ.continuous.integrable_of_hasCompactSupport hc
  have mψ : (∫ x, ψ x) = 0 := by
    unfold ψ
    rw [integral_sub iφ (iρ.const_mul m), integral_const_mul, mρ, mul_one]
    exact sub_self m
  have h0 := h ψ hψ cψ mψ
  have ia := hW.integrable_smul_left_of_hasCompactSupport hφ.continuous hc
  have ib := hW.integrable_smul_left_of_hasCompactSupport hρ.continuous cρ
  simp only [ψ, sub_smul, mul_smul] at h0
  have im : Integrable (fun t => m • (ρ t • W t)) volume := ib.smul m
  rw [integral_sub ia im, integral_smul] at h0
  rw [integral_smul_const]
  exact sub_eq_zero.mp h0

/-- A Banach-valued weak derivative determines a continuous representative
whose increments are precisely the integrals of that derivative. -/
theorem weak_primitive {u v : ℝ → X} (hu : MemLp u 2 volume) (hv : MemLp v 2 volume)
    (h : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ t, deriv φ t • u t) = -(∫ t, φ t • v t)) :
    ∃ U : ℝ → X, Continuous U ∧ U =ᵐ[volume] u ∧
      ∀ s t, U t - U s = ∫ r in s..t, v r := by
  have iu := hu.locallyIntegrable (by norm_num)
  have iv := hv.locallyIntegrable (by norm_num)
  have hi (a b : ℝ) : IntervalIntegrable v volume a b :=
    (iv.integrableOn_isCompact isCompact_uIcc).intervalIntegrable
  let V := fun t => ∫ r in (0:ℝ)..t, v r
  have hc : Continuous V := intervalIntegral.continuous_primitive hi 0
  have hV (s t : ℝ) : V t - V s = ∫ r in s..t, v r := by
    unfold V
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 s) (hi s t)]
    abel
  have hW : LocallyIntegrable (fun t => u t - V t) volume :=
    iu.sub hc.locallyIntegrable
  obtain ⟨c, he⟩ := constant_of_zero_pairing hW
    (fun _ hψ hs h₀ => zero_mean_pairing iu iv hc hV h hψ hs h₀)
  refine ⟨fun t => c + V t, continuous_const.add hc, ?_, ?_⟩
  · filter_upwards [he] with x hx
    exact (sub_eq_iff_eq_add.mp hx).symm
  · intro s t
    rw [add_sub_add_left_eq_sub, hV]

#print axioms weak_primitive

end LengthGrowth.RotatingFront.Rows.Edge
