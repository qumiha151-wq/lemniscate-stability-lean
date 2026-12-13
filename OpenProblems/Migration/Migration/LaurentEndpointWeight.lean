import Migration.LaurentTimeChange
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

noncomputable section
open Set MeasureTheory
namespace MigrationGeometry.RestartDuhamel.Laurent
open PhysicalModes
set_option maxHeartbeats 1000000

open Real

private theorem tent_area {d : ℝ} (hd : 0<d) :
    (∫ u in (0:ℝ)..d, 1 - u / d) = d/2 := by
  have p (u : ℝ) : HasDerivAt (fun x => x - x^2/(2*d)) (1-u/d) u := by
    apply ((hasDerivAt_id' u).sub (((hasDerivAt_id' u).pow 2).div_const (2*d))).congr_deriv
    field_simp
    ring
  have c : Continuous (fun x => 1-x/d) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => p x) (c.intervalIntegrable ..)]
  field_simp
  ring

/-- The lost weight at one endpoint costs at most one triangular area. -/
theorem weighted_half {m M : ℝ} (hm : 1≤m) (E : ℝ → ℝ) (ce : Continuous E)
    (pos : ∀ x, 0≤E x) (bound : ∀ x, E x ≤ M) :
    (∫ u in (0:ℝ)..π/2, E u - m * (E u * sin u)) ≤ M*(π/(2*m))/2 := by
  let d := π/(2*m)
  have hp := pi_pos
  have mp : 0<m := by linarith
  have hd : 0<d := by unfold d; positivity
  have h2 : d≤π/2 := by
    unfold d
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have sl (x : ℝ) (hx : x ∈ Icc 0 (π/2)) : x/d ≤ m*sin x := by
    have a := mul_le_mul_of_nonneg_left (Real.mul_le_sin hx.1 hx.2) mp.le
    rw [show x/d = m*(2/π*x) by unfold d; field_simp]
    exact a
  let G := fun u => E u - m * (E u * sin u)
  have cg : Continuous G := by unfold G; fun_prop
  have ct : Continuous (fun u => M*(1-u/d)) := by fun_prop
  have left : (∫ u in (0:ℝ)..d, G u) ≤ M*d/2 := by
    have a := intervalIntegral.integral_mono_on (μ:=volume) (f:=G)
      (g:=fun u => M*(1-u/d)) hd.le (cg.intervalIntegrable ..) (ct.intervalIntegrable ..)
      (fun x hx => by
        have r := mul_le_mul_of_nonneg_left (sl x ⟨hx.1,hx.2.trans h2⟩) (pos x)
        have l := mul_le_mul_of_nonneg_right (bound x)
          (sub_nonneg.mpr ((div_le_one hd).mpr hx.2))
        unfold G
        linarith only [r,l])
    rw [intervalIntegral.integral_const_mul,tent_area hd] at a
    linarith only [a]
  have right : (∫ u in d..π/2, G u) ≤ 0 := by
    apply le_trans (b:=∫ _ in d..π/2,(0:ℝ)) _ (by simp)
    apply intervalIntegral.integral_mono_on h2 (cg.intervalIntegrable ..)
      (continuous_const.intervalIntegrable ..)
    intro x hx
    have h : 1 ≤ m * sin x := ((one_le_div hd).mpr hx.1).trans
      (sl x ⟨hd.le.trans hx.1,hx.2⟩)
    unfold G
    linarith only [mul_le_mul_of_nonneg_left h (pos x)]
  change (∫ u in (0:ℝ)..π/2, G u) ≤ M*d/2
  rw [←intervalIntegral.integral_add_adjacent_intervals
    (cg.intervalIntegrable 0 d) (cg.intervalIntegrable d (π/2))]
  exact (add_le_add left right).trans_eq (by rw [add_zero])

end MigrationGeometry.RestartDuhamel.Laurent
#print axioms MigrationGeometry.RestartDuhamel.Laurent.weighted_half
