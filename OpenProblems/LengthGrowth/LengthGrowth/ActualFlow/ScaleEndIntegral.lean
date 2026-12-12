import LengthGrowth.ActualFlow.ScaleEndBound
import Mathlib.MeasureTheory.Function.L2Space

/-! Integrable endpoint corrections at first-order Sobolev regularity.
The two entries of a jet may be arbitrary L² functions. All bounds and
measurability assumptions refer only to the interval of integration. -/

noncomputable section
open MeasureTheory Set
namespace LengthGrowth.RotatingFront.Rows.Join

set_option maxHeartbeats 850000

abbrev endMeasure (L : ℝ) : Measure ℝ := volume.restrict (Ioc (0:ℝ) L)

def endNorm (L : ℝ) (f : ℝ → ℝ) : ℝ := Real.sqrt (∫ x in Ioc (0:ℝ) L, (f x)^2)

variable {L : ℝ} {f g : ℝ → ℝ} {B C : ℝ}

private theorem end_inner (hf : MemLp f 2 (endMeasure L)) (hg : MemLp g 2 (endMeasure L)) :
    inner ℝ (hf.toLp f) (hg.toLp g) = ∫ x in Ioc (0:ℝ) L, f x * g x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  simp only [Real.inner_apply, hx, hy]

theorem endNorm_lp (hf : MemLp f 2 (endMeasure L)) : endNorm L f = ‖hf.toLp f‖ := by
  have hi := end_inner hf hf
  simp only [real_inner_self_eq_norm_sq, ← sq] at hi
  rw [endNorm, ← hi, Real.sqrt_sq (norm_nonneg _)]

private structure EndSize (L : ℝ) (f : ℝ → ℝ) (B : ℝ) : Prop where
  mem : MemLp f 2 (endMeasure L)
  le : endNorm L f ≤ B

private theorem EndSize.abs (hf : MemLp f 2 (endMeasure L)) :
    EndSize L (fun x => |f x|) (endNorm L f) := by
  constructor
  · simpa only [Real.norm_eq_abs] using hf.norm
  · simp only [endNorm, sq_abs, le_refl]

private theorem EndSize.one (hL : 0 ≤ L) : EndSize L (fun _ => 1) (Real.sqrt L) := by
  constructor
  · exact memLp_const (1:ℝ)
  · rw [endNorm, ← intervalIntegral.integral_of_le hL]
    simp

private theorem EndSize.add (hf : EndSize L f B) (hg : EndSize L g C) :
    EndSize L (fun x => f x + g x) (B+C) := by
  refine ⟨hf.mem.add hg.mem, le_trans ?_ (add_le_add hf.le hg.le)⟩
  change endNorm L (f+g) ≤ _
  rw [endNorm_lp (hf.mem.add hg.mem), MemLp.toLp_add, endNorm_lp hf.mem, endNorm_lp hg.mem]
  exact norm_add_le _ _

theorem end_integral_bound {F : ℝ → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (hF : AEStronglyMeasurable F (endMeasure L))
    (hf : MemLp f 2 (endMeasure L)) (hg : MemLp g 2 (endMeasure L))
    (h : ∀ᵐ x ∂endMeasure L, |F x| ≤ A * (f x * g x)) :
    Integrable F (endMeasure L) ∧
    (∫ x in Ioc (0:ℝ) L, |F x|) ≤ A * (endNorm L f * endNorm L g) := by
  have hfg : Integrable (fun x => A * (f x * g x)) (endMeasure L) :=
    (hf.integrable_mul hg).const_mul A
  have hi : Integrable F (endMeasure L) :=
    hfg.mono' hF (by simpa only [Real.norm_eq_abs] using h)
  refine ⟨hi, (integral_mono_ae hi.abs hfg h).trans ?_⟩
  rw [integral_const_mul, endNorm_lp hf, endNorm_lp hg]
  apply mul_le_mul_of_nonneg_left _ hA
  rw [← end_inner hf hg]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  exact norm_inner_le_norm _ _

private theorem EndSize.estimate {F : ℝ → ℝ} {A : ℝ} (hf : EndSize L f B) (hg : EndSize L g C)
    (hA : 0 ≤ A) (hF : AEStronglyMeasurable F (endMeasure L))
    (h : ∀ᵐ x ∂endMeasure L, |F x| ≤ A * (f x * g x)) :
    Integrable F (endMeasure L) ∧ (∫ x in Ioc (0:ℝ) L, |F x|) ≤ A * (B*C) := by
  obtain ⟨hi, hb⟩ := end_integral_bound hA hF hf.mem hg.mem h
  exact ⟨hi, hb.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul hf.le hg.le (Real.sqrt_nonneg _) ((Real.sqrt_nonneg _).trans hf.le)) hA)⟩

variable {m D : ℝ} {k p u v w z : ℝ → ℝ}

private theorem rest_meas (m : ℝ) (hk : AEStronglyMeasurable k (endMeasure L))
    (hu : MemLp u 2 (endMeasure L)) (hv : MemLp v 2 (endMeasure L)) :
    AEStronglyMeasurable (fun x => endpointRest m (k x) (u x) (v x)) (endMeasure L) := by
  have hu' := hu.aestronglyMeasurable
  exact ((hv.aestronglyMeasurable.pow 2).div₀ aestronglyMeasurable_const).sub
    (((((hk.pow 2).const_mul 3).mul (hu'.pow 2)).add ((hk.const_mul 2).mul (hu'.pow 3))).add
      ((hu'.pow 4).div₀ aestronglyMeasurable_const) |>.const_mul m)

private theorem term_meas (m : ℝ) (hk : AEStronglyMeasurable k (endMeasure L))
    (hp : AEStronglyMeasurable p (endMeasure L))
    (hu : MemLp u 2 (endMeasure L)) (hv : MemLp v 2 (endMeasure L)) :
    AEStronglyMeasurable (fun x => endpointTerm m (k x) (p x) (u x) (v x)) (endMeasure L) := by
  simp only [endpointTerm_split]
  exact (((hp.const_mul 2).mul hv.aestronglyMeasurable).sub
    (((hk.pow 3).const_mul (2*m)).mul hu.aestronglyMeasurable)).add (rest_meas m hk hu hv)


/-- No interval-length factor is needed for the nonlinear part. -/
theorem endpointRest_integral (hm : 1/2 ≤ m) (hm' : m ≤ 3/2) (hD : 0 ≤ D)
    (hk : AEStronglyMeasurable k (endMeasure L))
    (hu : MemLp u 2 (endMeasure L)) (hw : MemLp w 2 (endMeasure L))
    (hv : MemLp v 2 (endMeasure L)) (hz : MemLp z 2 (endMeasure L))
    (hb : ∀ᵐ x ∂endMeasure L, |k x| ≤ D ∧ |u x| ≤ 1 ∧ |w x| ≤ 1) :
    Integrable (fun x => endpointRest m (k x) (u x) (v x) -
      endpointRest m (k x) (w x) (z x)) (endMeasure L) ∧
    (∫ x in Ioc (0:ℝ) L, |endpointRest m (k x) (u x) (v x) -
      endpointRest m (k x) (w x) (z x)|) ≤ endCoeff D *
        ((endNorm L u + endNorm L w + endNorm L v + endNorm L z) *
          (endNorm L (u-w) + endNorm L (v-z))) := by
  have h₁ := (((EndSize.abs hu).add (EndSize.abs hw)).add (EndSize.abs hv)).add (EndSize.abs hz)
  have h₂ := (EndSize.abs (hu.sub hw)).add (EndSize.abs (hv.sub hz))
  refine h₁.estimate h₂ (endCoeff_nonneg hD)
    ((rest_meas m hk hu hv).sub (rest_meas m hk hw hz)) ?_
  filter_upwards [hb] with x hx
  exact endpointRest_point hm hm' hx.1 hx.2.1 hx.2.2 (v x) (z x)

/-- The full endpoint correction only needs a square-root length factor. -/
theorem endpointTerm_integral (hL : 0 ≤ L) (hm : 1/2 ≤ m) (hm' : m ≤ 3/2) (hD : 0 ≤ D)
    (hk : AEStronglyMeasurable k (endMeasure L)) (hp : AEStronglyMeasurable p (endMeasure L))
    (hu : MemLp u 2 (endMeasure L)) (hw : MemLp w 2 (endMeasure L))
    (hv : MemLp v 2 (endMeasure L)) (hz : MemLp z 2 (endMeasure L))
    (hb : ∀ᵐ x ∂endMeasure L, |k x| ≤ D ∧ |p x| ≤ D ∧ |u x| ≤ 1 ∧ |w x| ≤ 1) :
    Integrable (fun x => endpointTerm m (k x) (p x) (u x) (v x) -
      endpointTerm m (k x) (p x) (w x) (z x)) (endMeasure L) ∧
    (∫ x in Ioc (0:ℝ) L, |endpointTerm m (k x) (p x) (u x) (v x) -
      endpointTerm m (k x) (p x) (w x) (z x)|) ≤ endCoeff D *
        ((Real.sqrt L + endNorm L v + endNorm L z) *
          (endNorm L (u-w) + endNorm L (v-z))) := by
  have h₁ := ((EndSize.one hL).add (EndSize.abs hv)).add (EndSize.abs hz)
  have h₂ := (EndSize.abs (hu.sub hw)).add (EndSize.abs (hv.sub hz))
  refine h₁.estimate h₂ (endCoeff_nonneg hD)
    ((term_meas m hk hp hu hv).sub (term_meas m hk hp hw hz)) ?_
  filter_upwards [hb] with x hx
  exact endpointTerm_point hm hm' hx.1 hx.2.1 hx.2.2.1 hx.2.2.2 (v x) (z x)

#print axioms end_integral_bound
#print axioms endpointRest_integral
#print axioms endpointTerm_integral
end LengthGrowth.RotatingFront.Rows.Join
