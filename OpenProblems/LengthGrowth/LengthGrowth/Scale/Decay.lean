import LengthGrowth.Scale.Length

/-! Converting a weighted energy estimate into a differential inequality. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Scale
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

section

open Real MeasureTheory
open scoped Interval

/-- Scalar consequence of a scale bound on the terminal energy.
Here m is an upper bound for the curvature and N is the dissipation. -/
theorem scale_energy {p m q H a B E N : ℝ} (hp : 0 < p)
    (eq : q = 6/p-2) (he : 0 < E) (hm : 0 < m)
    (ha : 0 < a) (hh : 0 < H)
    (peak : m^6 ≤ B*E*N) (small : (a/m)^p * E ≤ H) :
    E^(q+1) ≤ ((H/a^p)^(6/p)*B) * N := by
  have hp' := Real.rpow_pos_of_pos ha p
  have mp := Real.rpow_pos_of_pos hm p
  rw [Real.div_rpow ha.le hm.le] at small
  have g : E ≤ H/a^p * m^p := by
    rw [div_mul_eq_mul_div,div_le_iff₀ mp] at small
    rw [div_mul_eq_mul_div,le_div_iff₀ hp']
    linarith
  have w := Real.rpow_le_rpow he.le g (by positivity : (0:ℝ) ≤ 6/p)
  have pow : (m^p)^(6/p:ℝ) = m^6 := by
    rw [← Real.rpow_mul hm.le,show p*(6/p)=6 by field_simp]
    norm_cast
  rw [Real.mul_rpow (by positivity) mp.le,pow] at w
  have y := w.trans (mul_le_mul_of_nonneg_left peak
    (Real.rpow_nonneg (by positivity : 0 ≤ H/a^p) (6/p)))
  rw [eq,show (6/p-2)+1=6/p-1 by ring,Real.rpow_sub_one he.ne',div_le_iff₀ he]
  linarith only [y]

theorem dissipation_decay {E N : ℝ → ℝ} {S q C : ℝ} (hs : 0 < S)
    (hq : 0 < q) (hc : 0 < C) (ce : Continuous E) (ep : ∀ t ∈ Icc 0 S, 0 < E t)
    (law : ∀ t ∈ Ioo 0 S, HasDerivAt E (-N t) t)
    (loss : ∀ t ∈ Ioo 0 S, E t^(q+1) ≤ C * N t) :
    E S ≤ (C / (q*S)) ^ q⁻¹ := by
  let f := fun s => -(E s ^ (-q))
  have cf : ContinuousOn f (Icc (0:ℝ) S) := by
    intro u hu
    exact ((Real.continuousAt_rpow_const (E u) (-q) (Or.inl
      (ep u hu).ne')).comp ce.continuousAt).neg.continuousWithinAt
  have u : f S - f 0 ≤ ∫ _t in (0:ℝ)..S, -(q/C) := by
    apply integrate_upper hs.le cf continuous_const
    intro t ht
    have h := ep t (Ioo_subset_Icc_self ht)
    refine ⟨_,((law t ht).rpow_const (p:=-q) (Or.inl h.ne')).neg,?_⟩
    rw [show -q-1=-(q+1) by ring,Real.rpow_neg h.le]
    have w := loss t ht
    have b := Real.rpow_pos_of_pos h (q+1)
    field_simp
    linarith only [w]
  rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero] at u
  dsimp [f] at u
  have a := ep S (right_mem_Icc.mpr hs.le)
  have z := Real.rpow_pos_of_pos (ep 0 (left_mem_Icc.mpr hs.le)) (-q)
  rw [Real.rpow_neg a.le] at u
  have s : E S^q ≤ C / (q*S) := by
    have w : q*S/C ≤ (E S^q)⁻¹ := by
      rw [mul_comm q S,mul_div_assoc]
      linarith only [u,z]
    have b := Real.rpow_pos_of_pos a q
    rw [div_le_iff₀ hc,← div_eq_inv_mul,le_div_iff₀ b] at w
    rw [le_div_iff₀ (by positivity)]
    linarith only [w]
  have f₀ := Real.rpow_le_rpow (Real.rpow_nonneg a.le q) s (by positivity : 0 ≤ q⁻¹)
  rwa [← Real.rpow_mul a.le,mul_inv_cancel₀ hq.ne',Real.rpow_one] at f₀

end

section

open Real MeasureTheory
open scoped Interval

namespace Comparison
variable {b C R₀ E₀ S p : ℝ} {E D J : ℝ → ℝ → ℝ}
    (h : Comparison b C R₀ E₀ S E D J)
    (hb : 0 < b) (b1 : b ≤ 1) (hc : 0 ≤ C)
    (hp : 0 < p) (small : 4*p < 1) (good : C * cost b p < 1+C)
include h hb b1 hc hp small good

theorem terminal {t : ℝ} (ht : t ∈ Icc 0 S) {R : ℝ} (hr : 0 ≤ R) :
    R^p * E t R ≤ R₀^p * E₀ := by
  have d : 0 ≤ ∫ s in (0:ℝ)..t, D s R :=
    intervalIntegral.integral_nonneg ht.1 fun s hs =>
      h.nnD s ⟨hs.1,hs.2.trans ht.2⟩ R hr
  exact le_trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right d) (Real.rpow_nonneg hr p))
    (h.power hb b1 hc hp small good ht hr)

theorem decay {a B : ℝ} (hs : 0 < S) (h0 : 0 < E₀) (ha : 0 < a) (hB : 0 < B)
    {G N : ℝ → ℝ}
    (cg : Continuous G) (ep : ∀ t ∈ Icc 0 S, 0 < G t)
    (law : ∀ t ∈ Ioo 0 S, HasDerivAt G (-N t) t)
    (full : ∀ t ∈ Ioo 0 S, ∃ m : ℝ, 0 < m ∧
      m^6 ≤ B * G t * N t ∧ E t (a/m) = G t) :
    G S ≤ (((R₀^p * E₀/a^p)^(6/p)*B)/((6/p-2)*S)) ^ (6/p-2)⁻¹ := by
  have q : 0 < 6/p-2 := sub_pos.mpr ((lt_div_iff₀ hp).mpr (by linarith))
  have w := h.start
  apply dissipation_decay hs q (by positivity) cg ep law
  intro t ht
  obtain ⟨m,hm,cap,all⟩ := full t ht
  have g := h.terminal hb b1 hc hp small good (Ioo_subset_Icc_self ht)
    (div_pos ha hm).le
  rw [all] at g
  exact scale_energy hp rfl (ep _ (Ioo_subset_Icc_self ht)) hm ha (by positivity) cap g

end Comparison

end

end LengthGrowth.Scale
