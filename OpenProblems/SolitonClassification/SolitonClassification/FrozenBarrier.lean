import SolitonClassification.UnstableLimit
import Mathlib.Topology.Semicontinuity.Basic

/-! A scalar comparison for the first half-turn and all later times.
The comparison remains valid when the increasing variable stops momentarily. -/
noncomputable section
open Set Filter
open scoped Topology
namespace ClosedSimilarity.FrozenStress

private theorem barrier_no_crossing {d : ℝ → ℝ} {s t : ℝ} (st : s ≤ t)
    (diff : ∀ x ∈ Icc s t, DifferentiableAt ℝ d x)
    (start : 0 ≤ d s)
    (rate : ∀ x ∈ Icc s t, -0.01 ≤ d x → d x ≤ 0 → 0 ≤ deriv d x) :
    0 ≤ d t := by
  by_contra! neg
  have cont : ContinuousOn d (Icc s t) :=
    fun x hx => (diff x hx).continuousAt.continuousWithinAt
  let v := max (d t) (-0.01)
  have vn : v < 0 := max_lt neg (by norm_num)
  obtain ⟨b,hb,hmin⟩ := (cont.lowerSemicontinuousOn.isCompact_inter_preimage_Iic
    isCompact_Icc v).exists_isMinOn (f:=id)
      ⟨t,right_mem_Icc.mpr st,show d t ≤ v from le_max_left _ _⟩ continuous_id.continuousOn
  have cb : ContinuousOn d (Icc s b) := cont.mono (Icc_subset_Icc_right hb.1.2)
  obtain ⟨a,ha,hmax⟩ := (cb.upperSemicontinuousOn.isCompact_inter_preimage_Ici
    isCompact_Icc 0).exists_isMaxOn (f:=id)
      ⟨s,left_mem_Icc.mpr hb.1.1,show d s ∈ Ici 0 from start⟩ continuous_id.continuousOn
  have sub : Icc a b ⊆ Icc s t := Icc_subset_Icc ha.1.1 hb.1.2
  have mon : MonotoneOn d (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b) (cont.mono sub)
      (fun x hx => (diff x (sub (interior_subset hx))).differentiableWithinAt)
    rw [interior_Icc]
    intro x hx
    have xt := sub (Ioo_subset_Icc_self hx)
    apply rate x xt
    · by_contra! small
      have bx : b ≤ x := hmin (show x ∈ Icc s t ∩ d ⁻¹' Iic v from
        ⟨xt,show d x ≤ v from small.le.trans (le_max_right _ _)⟩)
      exact hx.2.not_ge bx
    · by_contra! big
      have xa : x ≤ a := hmax (show x ∈ Icc s b ∩ d ⁻¹' Ici 0 from
        ⟨⟨xt.1,hx.2.le⟩,show 0 ≤ d x from big.le⟩)
      exact hx.1.not_ge xa
  have up := mon (left_mem_Icc.mpr ha.1.2) (right_mem_Icc.mpr ha.1.2) ha.1.2
  exact vn.not_ge ((show 0 ≤ d a from ha.2).trans (up.trans hb.2))

/-- The argument needs a differential bound only in the strip [0,1/2]. -/
theorem frozen_barrier {h q : ℝ → ℝ} {s t : ℝ} (st : s ≤ t)
    (big : ∀ x ∈ Icc s t, 4/3 ≤ h x)
    (dh : ∀ x ∈ Icc s t, DifferentiableAt ℝ h x)
    (mono : ∀ x ∈ Icc s t, 0 ≤ deriv h x)
    (dq : ∀ x ∈ Icc s t, DifferentiableAt ℝ q x)
    (start : 0.5 ≤ q s)
    (drift : ∀ x ∈ Icc s t, 0 ≤ q x → q x ≤ 0.5 →
      -(1.1*q x + 0.64/h x) * (deriv h x / h x^2) ≤ deriv q x) :
    (0.1 + 0.8/h t)^2 ≤ q t ∧ 0.01 ≤ q t := by
  let z (x : ℝ) := 0.1 + 0.8/h x
  let d (x : ℝ) := q x - z x ^ 2
  have pos (x : ℝ) (hx : x ∈ Icc s t) : 0 < h x := by linarith only [big x hx]
  have bounds (x : ℝ) (hx : x ∈ Icc s t) : 0.1 ≤ z x ∧ z x ≤ 0.7 := by
    have p := pos x hx
    have ub : 0.8 / h x ≤ 0.6 := (div_le_iff₀ p).mpr (by linarith only [big x hx])
    unfold z
    constructor
    · exact le_add_of_nonneg_right (by positivity)
    · linarith only [ub]
  have sq (x : ℝ) (hx : x ∈ Icc s t) : 0.01 ≤ z x ^ 2 ∧ z x ^ 2 ≤ 0.49 := by
    obtain ⟨l,u⟩ := bounds x hx
    constructor <;> nlinarith only [l,u]
  have dd (x : ℝ) (hx : x ∈ Icc s t) :
      HasDerivAt d (deriv q x + 1.6*z x*(deriv h x / h x^2)) x := by
    have dz : HasDerivAt z (-(0.8 * deriv h x) / h x^2) x := by
      apply (((hasDerivAt_const x (0.1:ℝ)).add
        ((hasDerivAt_const x (0.8:ℝ)).div (dh x hx).hasDerivAt (pos x hx).ne'))).congr_deriv
      ring
    apply ((dq x hx).hasDerivAt.sub (dz.pow 2)).congr_deriv
    ring
  have out : 0 ≤ d t := by
    apply barrier_no_crossing st (fun x hx => (dd x hx).differentiableAt)
    · unfold d
      linarith only [start,(sq s (left_mem_Icc.mpr st)).2]
    intro x hx lo hi
    unfold d at lo hi
    obtain ⟨l,u⟩ := sq x hx
    have der := drift x hx (by linarith only [lo,l]) (by linarith only [hi,u])
    obtain ⟨zl,zu⟩ := bounds x hx
    have ratio : 0.64 / h x = 0.8*(z x - 0.1) := by unfold z; ring
    have coeff : 1.1*q x + 0.64/h x ≤ 1.6*z x := by
      nlinarith only [hi,ratio,zl,zu,mul_nonneg (show 0 ≤ z x by linarith) (sub_nonneg.mpr zu)]
    have scale := mul_le_mul_of_nonneg_right coeff
      (div_nonneg (mono x hx) (sq_nonneg (h x)))
    rw [(dd x hx).deriv]
    linarith only [der,scale]
  exact ⟨sub_nonneg.mp out,(sq t (right_mem_Icc.mpr st)).1.trans (sub_nonneg.mp out)⟩

#print axioms frozen_barrier
end ClosedSimilarity.FrozenStress
