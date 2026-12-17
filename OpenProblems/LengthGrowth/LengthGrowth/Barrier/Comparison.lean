import LengthGrowth.Barrier.Perturbations

/-! One barrier for exact paths and their divided differences. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Barrier
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

section

open Real
theorem factor_nonneg (t : ℝ) : 0 ≤ factor t := by linarith only [factor_lo t]

theorem force_bound {v w : Lines} {r : List ℤ} {t c : ℝ} {a b : FourVec}
    (ha : ‖a‖ ≤ c*(3/2*tol)) (hb : ‖b‖ ≤ c*(25*tube v w r t^2)) :
    ‖a + factor t • b‖ ≤ c*allowance v w r t := by
  apply (norm_add_le ..).trans
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (factor_nonneg t)]
  unfold allowance
  exact (add_le_add ha (mul_le_mul_of_nonneg_left hb (factor_nonneg t))).trans (by
    exact le_of_eq (by ring))

variable {y v w : Lines} {r : List ℤ} {p q : Param} {u x : ℝ → FourVec} {t : ℝ}

theorem offset {a b : FourVec} {R : ℝ}
    (h : ‖a-b‖ ≤ R) (p : Param) (v w : Lines) (t : ℝ)
    (hb : b = columns (values v t) (values w t) p) : ‖a‖ ≤ ‖p‖ * spread v w t + R := by
  subst b
  refine le_trans ?_ (add_le_add (spread_bound v w t p) h)
  simpa only [add_sub_cancel] using
    norm_add_le (columns (values v t) (values w t) p) (a-columns (values v t) (values w t) p)

theorem one_offset (hp : ‖p‖ ≤ shot) (he : ‖deviation y v w p u t‖ ≤ draw r t) :
    ‖u t - values y t‖ ≤ tube v w r t := by
  unfold deviation predicted at he
  rw [←sub_sub] at he
  exact (offset he p v w t rfl).trans
    (add_le_add (mul_le_mul_of_nonneg_right hp (spread_nn ..)) le_rfl)

theorem Sound.inside (h : Sound y v w r) (hu : Orbit y v w p u)
    (hp : ‖p‖ ≤ shot) (ht : t ∈ Icc 0 π) :
    ‖deviation y v w p u t‖ ≤ draw r t := by
  rw [←one_mul (draw r t)]
  refine h.control one_pos hu.deviation_continuous hu.deviation_zero ?_ ht
  intro s hs eq
  have hit := Ioo_subset_Icc_self hs
  rw [one_mul] at eq
  have inc := one_offset hp (norm_bound eq.le (h.nonneg hit))
  have rem := remainder_bound (h.core.1.bound s) (h.tube_size hit).2 inc
  exact ⟨_,hu.equation s,force_bound (by rw [one_mul]; exact h.defect_size hp s)
    (by rw [one_mul]; exact rem)⟩

theorem Sound.offset_size (h : Sound y v w r) (hu : Orbit y v w p u)
    (hp : ‖p‖ ≤ shot) (ht : t ∈ Icc 0 π) :
    ‖u t - values y t‖ ≤ tube v w r t :=
  one_offset hp (h.inside hu hp ht)

end

section

open Real
variable {y v w : Lines} {r : List ℤ} {p q : Param} {u x : ℝ → FourVec} {t : ℝ}

theorem two_offsets (he : ‖deviation y v w p u t - deviation y v w q x t‖ ≤
    ratio p q * draw r t) :
    ‖(u t - values y t) - (x t - values y t)‖ ≤ ratio p q * tube v w r t := by
  have a : ‖((u t - values y t) - (x t - values y t)) -
      columns (values v t) (values w t) (p-q)‖ ≤ ratio p q * draw r t := by
    unfold deviation predicted at he
    rw [←columns_sub]
    convert he using 2
    abel
  apply (offset a (p-q) v w t rfl).trans
  rw [tube,mul_add,←mul_assoc,ratio_mul]

theorem Sound.forcing_lip (h : Sound y v w r) (hu : Orbit y v w p u)
    (hx : Orbit y v w q x) (hp : ‖p‖ ≤ shot) (hq : ‖q‖ ≤ shot)
    (ht : t ∈ Icc 0 π)
    (he : ‖deviation y v w p u t - deviation y v w q x t‖ ≤ ratio p q * draw r t) :
    ‖forcing y v w p u t - forcing y v w q x t‖ ≤ ratio p q * allowance v w r t := by
  unfold forcing
  rw [add_sub_add_comm,←smul_sub]
  apply force_bound (h.defect_lip p q t)
  have z := h.tube_size ht
  apply (remainder_lip (h.core.1.bound t) z.2 (h.offset_size hu hp ht)
    (h.offset_size hx hq ht)).trans
  apply (mul_le_mul_of_nonneg_left (two_offsets he) (mul_nonneg (by norm_num) z.1)).trans
  exact le_of_eq (by ring)

theorem Sound.together (h : Sound y v w r) (hu : Orbit y v w p u)
    (hx : Orbit y v w q x) (hp : ‖p‖ ≤ shot) (hq : ‖q‖ ≤ shot)
    (hn : p ≠ q) (ht : t ∈ Icc 0 π) :
    ‖deviation y v w p u t - deviation y v w q x t‖ ≤ ratio p q * draw r t := by
  have hc := hu.deviation_continuous.sub hx.deviation_continuous
  have hi : (deviation y v w p u - deviation y v w q x) 0 = 0 := by
    rw [Pi.sub_apply,hu.deviation_zero,hx.deviation_zero,sub_zero]
  refine h.control (ratio_pos hn) hc hi ?_ ht
  intro s hs eq
  have hit := Ioo_subset_Icc_self hs
  have e := norm_bound eq.le (mul_nonneg (ratio_nonneg p q) (h.nonneg hit))
  exact ⟨_,hu.difference hx s,h.forcing_lip hu hx hp hq hit e⟩

/-- Common terminal estimates, valid for an arbitrary selection of exact
solutions with these initial conditions. -/
theorem Sound.at_stop (h : Sound y v w r) {U : Param → ℝ → FourVec}
    (hu : ∀ a, Orbit y v w a (U a)) (hp : ‖p‖ ≤ shot) (hq : ‖q‖ ≤ shot) :
    ‖deviation y v w p (U p) π‖ ≤ 1/10^9 ∧
      ‖deviation y v w p (U p) π - deviation y v w q (U q) π‖ ≤ 1/30 * ‖p-q‖ := by
  have ht : π ∈ Icc 0 π := right_mem_Icc.mpr pi_pos.le
  refine ⟨(h.inside (hu p) hp ht).trans h.terminal.le,?_⟩
  by_cases he : p = q
  · subst q
    simp
  apply (h.together (hu p) (hu q) hp hq he ht).trans
  apply (mul_le_mul_of_nonneg_left h.terminal.le (ratio_nonneg p q)).trans
  unfold ratio shot
  exact le_of_eq (by ring)

end

end LengthGrowth.Barrier
