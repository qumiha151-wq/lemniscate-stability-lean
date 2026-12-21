import LengthGrowth.TwoEnds.SourceBands

/-! # A summable one-derivative gain on every inner time strip -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 420000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows
open Join Quarter Cut Closing
open Real
open LengthGrowth.Inflections
namespace Motion

variable {a : Profile} {R m l w A B C η s t : ℝ} {n : ℤ}
variable {u v : ℝ → ℝ} {d : LowJet}

variable {L : ℝ → ℝ}

variable {x y : Sources}

namespace Neumann


namespace Data
variable (M : Data) {ξ : ℝ}

variable {a T : ℝ} {n : ℕ}

theorem Modal.absolute (h : M.Modal) (v : sin ξ = 0) (hs : 0 < s) (ht : s < T) :
    AbsolutelyContinuousOnInterval (M.mode ξ) s T := by
  have e := uniqueDiffOn_Icc ht
  apply ContDiffOn.absolutelyContinuousOnInterval
  rw [uIcc_of_le ht.le,contDiffOn_one_iff_derivWithin e]
  refine ⟨fun _ h₁ => (h.equation ξ v _ (hs.trans_le h₁.1)).differentiableAt.differentiableWithinAt,
    (h.toRegular.rate M ξ).continuousOn.congr fun t k => ?_⟩
  exact (h.equation ξ v t (hs.trans_le k.1)).hasDerivWithinAt.derivWithin (e _ k)

theorem Modal.improve (h : M.Modal) (hs : 0 < s) (ha : s < a) (ht : a ≤ T) (r : ℕ)
    (hf : M.BandsOn s T r) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ N : ℝ in atTop, ∀ I : Finset ℕ, (I.card : ℝ) ≤ N →
      (∀ i ∈ I, N ≤ nu i ∧ nu i ≤ 2*N) →
      ∀ t ∈ Icc a T, (∑ i ∈ I, |nu i ^ (r+1) * M.mode (nu i) t|) ≤
        2^(r+1)*D/Real.sqrt N := by
  obtain ⟨C,hC,hb⟩ := hf
  have hsT := ha.trans_le ht
  obtain ⟨α,hα,hq⟩ := h.toRegular.coercive M hsT.le
  let J := (endNorm 1 (M.V s))^2/2
  have hJ : 0 ≤ J := by unfold J; positivity
  refine ⟨Real.sqrt (1+C/α^2),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),mode_rapid hα (sub_pos.mpr ha) hJ r]
    with N hn hd I hi hx t hta
  have hp := zero_lt_one.trans_le hn
  have hr := mode_block I nu (fun i => M.mode (nu i)) (fun i => M.force (nu i))
    (q := fun t => (M.width t)⁻¹ ^ 4) hsT.le hα hp (fun i h => (hx i h).1)
    ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => hq t (Ioc_subset_Icc_self ht))
    (fun i _ => h.absolute M (nu_sin i) hs hsT)
    (fun i _ => (ae_restrict_mem measurableSet_Ioc).mono fun t ht =>
      (h.law M (nu_sin i) (hs.trans ht.1)).congr_deriv (by ring))
    (by positivity : 0 ≤ C*N^4/(N^r)^2)
    ((ae_restrict_mem measurableSet_Ioc).mono fun t ht =>
      hb t (Ioc_subset_Icc_self ht) N hn I hx) t ⟨ha.le.trans hta.1,hta.2⟩
  have hu : (∑ i ∈ I, (M.mode (nu i) s)^2) ≤ J :=
    bessel_cos I nu (fun i _ => zero_lt_one.trans_le (nu_ge i))
      (fun i _ => nu_sin i) nu_injective.injOn (read_mem (h.curvature.uncurry_left s) 1)
  simp only [bandEnergy,pow_zero,one_mul] at hr
  exact mode_root I nu (fun i => M.mode (nu i) t) r hn (Real.sqrt_nonneg (1+C/α^2))
    hi hx (mode_gain hn hα hC r (hd (t-s) (by linarith [hta.1]))
      (hr.trans (add_le_add (mul_le_mul_of_nonneg_left hu (Real.exp_pos _).le) le_rfl)))

end Data
end Neumann
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Neumann.Data.Modal.improve
