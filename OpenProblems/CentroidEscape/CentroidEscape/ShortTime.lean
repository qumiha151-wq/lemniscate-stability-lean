import CentroidEscape.ShortWindow
import Mathlib.Tactic.Module

noncomputable section
open Set Real
open scoped Topology
namespace CentroidEscape.Short
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

/-- Only the ordinary time derivative of a single solution is needed. -/
theorem time_deriv (p : Three) {t : ℝ} (ht : t ∈ Icc 0 U) :
    HasDerivAt (G p) (W p t) t := by
  have v := shootingFlow_derivative U u_pos.le (shootingInitial p) ht
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact hasDerivAt_pi.mp v 1
  · exact (hasDerivAt_pi.mp v 2).const_mul 4
  · exact (hasDerivAt_pi.mp v 5).const_mul 64

theorem velocity {p q : Three} {s t : ℝ} :
    ‖W p s-W q t‖ ≤ 512*‖trace p s-trace q t‖ := by
  have h := shootingProjection_lipschitz.norm_sub_le
    (clippedField (trace p s)) (clippedField (trace q t))
  have k := clippedField_lipschitz.norm_sub_le (trace p s) (trace q t)
  norm_num only [NNReal.coe_ofNat] at h k
  unfold W
  linarith only [h,k,norm_nonneg (trace p s-trace q t)]

theorem space_velocity {p q : Three} (a : p ∈ window) (b : q ∈ window)
    {t : ℝ} (ht : t ∈ Icc 0 U) :
    ‖W p t-W q t‖ ≤ 4000000000*‖p-q‖ := by
  refine velocity.trans ?_
  linarith only [state_lip a b ht, norm_nonneg (p-q)]

theorem time_remainder (p : Three) {t s : ℝ} (ht : t ∈ Icc 0 U) (hs : s ∈ Icc 0 U) :
    ‖G p s-G p t-(s-t) • W p t‖ ≤ 1024*(s-t)^2 := by
  let f := fun r : ℝ => G p r-(r-t) • W p t
  have inside' {r : ℝ} (hr : r ∈ uIcc t s) : r ∈ Icc 0 U :=
    ⟨(le_min ht.1 hs.1).trans hr.1,hr.2.trans (max_le ht.2 hs.2)⟩
  have diff (r : ℝ) (hr : r ∈ uIcc t s) : HasDerivAt f (W p r-W p t) r := by
    have a := (time_deriv p (inside' hr)).sub
      (((hasDerivAt_id' r).sub_const t).smul_const (W p t))
    rw [one_smul] at a
    exact a
  have bound (r : ℝ) (hr : r ∈ uIcc t s) : ‖W p r-W p t‖ ≤ 1024*|s-t| := by
    have z : |r-t| ≤ |s-t| := by
      rcases mem_uIcc.mp hr with h|h
      · rw [abs_of_nonneg (sub_nonneg.mpr h.1),
          abs_of_nonneg (sub_nonneg.mpr (h.1.trans h.2))]
        linarith only [h.2]
      · rw [abs_of_nonpos (sub_nonpos.mpr h.2),
          abs_of_nonpos (sub_nonpos.mpr (h.1.trans h.2))]
        linarith only [h.1]
    refine velocity.trans ?_
    linarith only [time_lip p (inside' hr) ht,z]
  have v := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r hr => (diff r hr).hasDerivWithinAt) bound (convex_uIcc t s)
    (left_mem_uIcc) (right_mem_uIcc)
  rw [Real.norm_eq_abs,mul_assoc,← sq,sq_abs] at v
  rw [show G p s-G p t-(s-t) • W p t = f s-f t by simp only [f,sub_self,zero_smul,sub_zero];abel]
  exact v

end CentroidEscape.Short
#print axioms CentroidEscape.Short.time_deriv
#print axioms CentroidEscape.Short.space_velocity
#print axioms CentroidEscape.Short.time_remainder
