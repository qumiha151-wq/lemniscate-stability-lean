import CentroidEscape.Intrinsic.Responses

/-! Error bounds for orbits, divided differences and the passive angle. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace CentroidEscape.Intrinsic
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

section

open Real

theorem tube_small : tube ≤ 1/10 := by norm_num [tube,shot]

theorem force_bound {c : ℝ} {a b : FourVec} (hc : 0 ≤ c)
    (ha : ‖a‖ ≤ c*(4*centralTol)) (hb : ‖b‖ ≤ c*(31*tube^2)) :
    ‖a + factor • b‖ ≤ c*forceTol := by
  apply (norm_add_le ..).trans
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos factor_pos]
  apply (add_le_add ha (mul_le_mul_of_nonneg_left hb factor_pos.le)).trans
  unfold forceTol tube centralTol factor shot
  linarith only [hc]

variable {s : Family}

theorem Sound.predicted_size (h : Sound s) {p : Param} (hp : ‖p‖ ≤ shot) (t : ℝ) :
    ‖predicted s p t - values s.y t‖ ≤ 30*shot := by
  refine (s.shift p (fun v => values v t) (values_norm h.left.size t)
    (values_norm h.mid.size t) (values_norm h.right.size t)).trans ?_
  linarith only [hp]

theorem Sound.predicted_lip (h : Sound s) (p q : Param) (t : ℝ) :
    ‖predicted s p t - predicted s q t‖ ≤ ratio p q * (30*shot) := by
  apply (s.pair p q (fun v => values v t) (values_norm h.left.size t)
    (values_norm h.mid.size t) (values_norm h.right.size t)).trans
  rw [mul_left_comm,ratio_mul]
  exact le_of_eq (by ring)

namespace Orbits
variable (z : Orbits s) {p q : Param} {t : ℝ}

theorem offset (h : Sound s) (hp : ‖p‖ ≤ shot) (ht : t ∈ Icc 0 π)
    (he : ‖z.deviation p t‖ ≤ radius s.y t) : ‖z.increment p t‖ ≤ tube := by
  unfold increment
  apply (norm_sub_le_norm_sub_add_norm_sub _ (predicted s p t) _).trans
  apply (add_le_add (he.trans (h.main.small ht)) (h.predicted_size hp t)).trans
  unfold tube shot
  norm_num

theorem inside (h : Sound s) (hp : ‖p‖ ≤ shot) (ht : t ∈ Icc 0 π) :
    ‖z.deviation p t‖ ≤ radius s.y t := by
  rw [←one_mul (radius s.y t)]
  refine h.main.control one_pos (z.deviation_continuous p) (z.deviation_zero p) ?_ ht
  intro x hx eq
  have hit := Ioo_subset_Icc_self hx
  rw [one_mul] at eq
  have inc := z.offset h hp hit (norm_bound eq.le (radius_pos _ hit.1).le)
  have rem := remainder_bound (h.main.size.1.bound x) tube_small inc
  exact ⟨_,z.equation p x,force_bound zero_le_one
    (by rw [one_mul]; exact h.defect_size hp x)
    (by rw [one_mul]; exact rem)⟩

theorem offset_size (h : Sound s) (hp : ‖p‖ ≤ shot) (ht : t ∈ Icc 0 π) :
    ‖z.increment p t‖ ≤ tube := z.offset h hp ht (z.inside h hp ht)

theorem two_offsets (h : Sound s) (ht : t ∈ Icc 0 π)
    (he : ‖z.deviation p t - z.deviation q t‖ ≤ ratio p q * radius s.y t) :
    ‖z.increment p t - z.increment q t‖ ≤ ratio p q * tube := by
  have v : z.increment p t - z.increment q t =
      (z.deviation p t-z.deviation q t)+(predicted s p t-predicted s q t) := by
    unfold increment deviation
    abel
  rw [v]
  apply (norm_add_le ..).trans
  apply (add_le_add he (h.predicted_lip p q t)).trans
  rw [←mul_add]
  apply mul_le_mul_of_nonneg_left _ (ratio_nonneg ..)
  unfold tube
  linarith only [h.main.small ht,shot_pos]

theorem forcing_lip (h : Sound s) (hp : ‖p‖ ≤ shot) (hq : ‖q‖ ≤ shot)
    (ht : t ∈ Icc 0 π)
    (he : ‖z.deviation p t - z.deviation q t‖ ≤ ratio p q * radius s.y t) :
    ‖z.forcing p t - z.forcing q t‖ ≤ ratio p q * forceTol := by
  unfold forcing
  rw [add_sub_add_comm,←smul_sub]
  apply force_bound (ratio_nonneg ..) (h.defect_lip p q t)
  apply (remainder_lip (h.main.size.1.bound t) tube_small (z.offset_size h hp ht)
    (z.offset_size h hq ht)).trans
  apply (mul_le_mul_of_nonneg_left (z.two_offsets h ht he)
    (mul_nonneg (by norm_num) tube_pos.le)).trans
  exact le_of_eq (by ring)

theorem together (h : Sound s) (hp : ‖p‖ ≤ shot) (hq : ‖q‖ ≤ shot)
    (ht : t ∈ Icc 0 π) :
    ‖z.deviation p t - z.deviation q t‖ ≤ ratio p q * radius s.y t := by
  by_cases hn : p = q
  · subst q
    simp [ratio]
  have hc := (z.deviation_continuous p).sub (z.deviation_continuous q)
  have hi : (z.deviation p - z.deviation q) 0 = 0 := by
    rw [Pi.sub_apply,z.deviation_zero,z.deviation_zero,sub_zero]
  refine h.main.control (ratio_pos hn) hc hi ?_ ht
  intro x hx eq
  have hit := Ioo_subset_Icc_self hx
  have e := norm_bound eq.le (mul_nonneg (ratio_nonneg ..) (radius_pos _ hit.1).le)
  exact ⟨_,z.difference p q x,z.forcing_lip h hp hq hit e⟩

end Orbits

end

section

open Real

theorem angle_estimate {x d r : ℝ → ℝ} (dx : ∀ t, HasDerivAt x
    (drift t * (factor * d t + r t)) t) (h₀ : x 0 = 0)
    {c : ℝ} (hc : 0 ≤ c) (hd : ∀ t ∈ Icc 0 π, |d t| ≤ c*(shot/50))
    (hr : ∀ t, ‖r t‖ ≤ c*(4*centralTol))
    {t : ℝ} (ht : t ∈ Icc 0 π) : |x t| ≤ c * (shot/4) := by
  have bound (u : ℝ) (hu : u ∈ Ico 0 π) :
      ‖drift u * (factor * d u + r u)‖ ≤ 2*(factor * (c*(shot/50)) + c*(4*centralTol)) := by
    have nd : 0 ≤ drift u := by
      unfold drift
      rw [sin_pi_sub]
      exact mul_nonneg (by norm_num) (sin_nonneg_of_nonneg_of_le_pi hu.1 hu.2.le)
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg nd]
    apply mul_le_mul (drift_hi u) _ (abs_nonneg _) (by norm_num)
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_of_pos factor_pos,←Real.norm_eq_abs (r u)]
    exact add_le_add (mul_le_mul_of_nonneg_left (hd u ⟨hu.1,hu.2.le⟩) factor_pos.le) (hr u)
  have p := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun u _ => (dx u).hasDerivWithinAt) bound t ht
  rw [h₀,sub_zero,sub_zero,Real.norm_eq_abs] at p
  apply p.trans
  unfold shot factor centralTol
  linarith only [hc,mul_le_mul_of_nonneg_left (ht.2.trans pi_lt_d2.le) hc]

namespace Orbits
variable {s : Family} (z : Orbits s) {p q : Param} {t : ℝ}

theorem angle_bound (h : Sound s) (hp : ‖p‖ ≤ shot) (ht : t ∈ Icc 0 π) :
    |z.angleError p t| ≤ shot/4 := by
  rw [←one_mul (shot/4)]
  refine angle_estimate (d := fun u => z.deviation p u 0) (r := angleDefect s p)
    (z.angle_equation p) (z.angle_zero p) zero_le_one ?_ ?_ ht
  · intro u hu
    rw [one_mul]
    exact (coord_four _ _).trans ((z.inside h hp hu).trans (h.main.small hu))
  · intro u
    rw [one_mul]
    exact h.angle_size hp u

theorem angle_difference (h : Sound s) (hp : ‖p‖ ≤ shot) (hq : ‖q‖ ≤ shot)
    (ht : t ∈ Icc 0 π) :
    |z.angleError p t-z.angleError q t| ≤ ‖p-q‖/4 := by
  rw [←ratio_mul p q,mul_div_assoc]
  refine angle_estimate (x := z.angleError p - z.angleError q)
    (d := fun u => z.deviation p u 0 - z.deviation q u 0)
    (r := fun u => angleDefect s p u - angleDefect s q u) ?_
    (by rw [Pi.sub_apply,z.angle_zero,z.angle_zero,sub_zero]) (ratio_nonneg ..) ?_
    (h.angle_lip p q) ht
  · intro u
    apply ((z.angle_equation p u).sub (z.angle_equation q u)).congr_deriv
    ring
  · intro u hu
    apply (coord_four (z.deviation p u - z.deviation q u) 0).trans
    exact (z.together h hp hq hu).trans
      (mul_le_mul_of_nonneg_left (h.main.small hu) (ratio_nonneg ..))

end Orbits

end

end CentroidEscape.Intrinsic
