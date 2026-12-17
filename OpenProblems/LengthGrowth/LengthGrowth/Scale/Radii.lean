import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Tactic.LinearCombination
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! Weighted dilation averages and the maximum over smaller scales. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Scale
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

section

open Real MeasureTheory
open scoped Interval

/-- The loss of resolution at the edge of a window. -/
def finer (b R u : ℝ) : ℝ := b * R * u^4

def layer (b R : ℝ) (P : ℝ → ℝ) : ℝ := ∫ u in (0:ℝ)..1, P (finer b R u)

theorem finer_cont (b R : ℝ) : Continuous (finer b R) :=
  continuous_const.mul (continuous_id.pow 4)

theorem finer_mem {b R u : ℝ} (hb : 0 < b) (b1 : b ≤ 1) (hr : 0 < R)
    (hu : u ∈ Ioc (0:ℝ) 1) : finer b R u ∈ Ioc 0 R := by
  have h := hu.1
  unfold finer
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ b * R * 1 := by gcongr; exact pow_le_one₀ h.le hu.2
    _ ≤ R := by simpa using mul_le_mul_of_nonneg_right b1 hr.le

theorem finer_mul {b R u p : ℝ} (hb : 0 < b) (hr : 0 < R) (hu : 0 < u) :
    (finer b R u) ^ p = b ^ p * R ^ p * u ^ ((4:ℝ) * p) := by
  unfold finer
  have h4 := Real.rpow_natCast_mul hu.le 4 p
  norm_num at h4
  rw [Real.mul_rpow (mul_pos hb hr).le (by positivity), Real.mul_rpow hb.le hr.le,h4]

def cost (b p : ℝ) : ℝ := b ^ (-p) / (1-4*p)

theorem cost_pos {b p : ℝ} (hb : 0 < b) (hp : 4*p < 1) :
    0 < cost b p := div_pos (Real.rpow_pos_of_pos hb _) (by linarith)

/-- Comparison with the exact integral of the power on the smaller windows. -/
theorem layer_bound {P : ℝ → ℝ} {b R p H : ℝ}
    (cp : Continuous P) (hb : 0 < b) (b1 : b ≤ 1) (hr : 0 < R) (hp : 4*p < 1)
    (top : ∀ r ∈ Ioc (0:ℝ) R, r ^ p * P r ≤ H) :
    R ^ p * layer b R P ≤ cost b p * H := by
  let e : ℝ := 4 * (-p)
  have he : -1 < e := by unfold e; linarith
  have m : IntervalIntegrable (fun x => x ^ e) volume (0:ℝ) 1 :=
    intervalIntegral.intervalIntegrable_rpow' he
  have h : (∫ u in (0:ℝ)..1, R ^ p * P (finer b R u)) ≤
      ∫ u in (0:ℝ)..1, (b^(-p) * H) * u^e := by
    apply intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
      (((cp.comp (finer_cont b R)).const_mul _).intervalIntegrable ..) (m.const_mul _)
    intro u hu
    have q := finer_mem hb b1 hr (u:=u) ⟨hu.1,hu.2.le⟩
    have j := (le_div_iff₀' (Real.rpow_pos_of_pos q.1 p)).mpr (top _ q)
    have w := mul_le_mul_of_nonneg_left j (Real.rpow_nonneg hr.le p)
    rw [div_eq_mul_inv, ← Real.rpow_neg q.1.le, finer_mul hb hr hu.1,
      Real.rpow_neg hr.le] at w
    apply w.trans
    dsimp [e]
    field_simp
    exact le_rfl
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl he),Real.one_rpow,Real.zero_rpow (by linarith : e+1 ≠ 0)] at h
  apply h.trans
  unfold cost e
  exact le_of_eq (by ring)

theorem layer_integral {P : ℝ → ℝ} {b R p H : ℝ}
    (cp : Continuous P) (hb : 0 < b) (b1 : b ≤ 1) (hr : 0 < R) (hp : 4*p < 1)
    (top : ∀ r ∈ Ioc (0:ℝ) R, r ^ p * P r ≤ H) :
    layer b R P ≤ cost b p * H * R ^ (-p) := by
  rw [Real.rpow_neg hr.le,← div_eq_mul_inv, le_div_iff₀' (Real.rpow_pos_of_pos hr _)]
  exact layer_bound cp hb b1 hr hp top

theorem power_exists {b C : ℝ} (hb : 0 < b) :
    ∃ p : ℝ, 0 < p ∧ 4*p < 1 ∧ C * cost b p < 1+C := by
  have l : ContinuousAt (fun x : ℝ => C * cost b x) 0 :=
    continuousAt_const.mul (((Real.continuousAt_const_rpow hb.ne').comp
      continuousAt_id.neg).div
      (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)) (by norm_num))
  have h : C * cost b 0 < 1+C := by simp [cost]
  have bnd : ∀ᶠ p in 𝓝[>] (0:ℝ), C * cost b p < 1+C :=
    (l.eventually_lt continuousAt_const h).filter_mono nhdsWithin_le_nhds
  have u : ∀ᶠ p in 𝓝[>] (0:ℝ), p < 1/4 :=
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/4)).filter_mono nhdsWithin_le_nhds
  have pos : ∀ᶠ p in 𝓝[>] (0:ℝ), 0 < p := self_mem_nhdsWithin
  obtain ⟨p,hp,hq,st⟩ := (pos.and (u.and bnd)).exists
  exact ⟨p,hp,by linarith,st⟩

end

section

open Real MeasureTheory
open scoped Interval

/-- If the mass on a scale is paid for by what is lost on smaller
scales, it decays as a power. Both the exponent and the cost are uniform
in the terminal time and in the function under study. -/
theorem record {P : ℝ → ℝ} {b C p R₀ E : ℝ}
    (cp : Continuous P) (hb : 0 < b) (b1 : b ≤ 1) (hc : 0 ≤ C)
    (hp : 0 < p) (small : 4*p < 1) (good : C * cost b p < 1+C)
    (r0 : 0 < R₀) (he : 0 ≤ E)
    (cap : ∀ r : ℝ, 0 ≤ r → P r ≤ E)
    (loss : ∀ r : ℝ, R₀ ≤ r → P r ≤ C * (layer b r P - P r))
    {R : ℝ} (hr : 0 ≤ R) : R ^ p * P R ≤ R₀ ^ p * E := by
  let value : ℝ → ℝ := fun r => r ^ p * P r
  have c : Continuous value := (Real.continuous_rpow_const hp.le).mul cp
  obtain ⟨s,hs,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hr) c.continuousOn
  apply (hmax (show R ∈ Icc (0:ℝ) R from ⟨hr,le_rfl⟩)).trans
  change s ^ p * P s ≤ _
  rcases le_total s R₀ with h|h
  · exact (mul_le_mul_of_nonneg_left (cap s hs.1) (Real.rpow_nonneg hs.1 p)).trans
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hs.1 h hp.le) he)
  have pos := r0.trans_le h
  have top : ∀ r ∈ Ioc (0:ℝ) s, r ^ p * P r ≤ s ^ p * P s := by
    intro r hr'
    exact hmax (show r ∈ Icc (0:ℝ) R from ⟨hr'.1.le,hr'.2.trans hs.2⟩)
  have l := mul_le_mul_of_nonneg_left (loss s h) (Real.rpow_nonneg pos.le p)
  have u := mul_le_mul_of_nonneg_left (layer_bound cp hb b1 pos small top) hc
  by_contra! j
  have y := mul_lt_mul_of_pos_right good
    ((mul_nonneg (Real.rpow_nonneg r0.le p) he).trans_lt j)
  linarith only [l,u,y]

theorem gain {b C : ℝ} (hb : 0 < b) (b1 : b ≤ 1) (hc : 0 ≤ C) :
    ∃ p : ℝ, 0 < p ∧ 4*p < 1 ∧
      ∀ (R₀ E : ℝ), 0 < R₀ → 0 ≤ E → ∀ P : ℝ → ℝ, Continuous P →
      (∀ r : ℝ, 0 ≤ r → P r ≤ E) →
      (∀ r : ℝ, R₀ ≤ r → P r ≤ C * (layer b r P - P r)) →
      ∀ R : ℝ, 0 ≤ R → R ^ p * P R ≤ R₀ ^ p * E := by
  obtain ⟨p,hp,sp,g⟩ := power_exists (C:=C) hb
  exact ⟨p,hp,sp,fun _ _ r e _ cp cap loss _ h =>
    record cp hb b1 hc hp sp g r e cap loss h⟩

end

end LengthGrowth.Scale
