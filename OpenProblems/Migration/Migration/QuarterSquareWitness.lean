import Migration.QuarterCenterMoments

/-! A witness for the square norm may be restricted to the static modes.
We charge perturbations in the actual path norm with a scalar high-frequency
majorant and two weighted square inequalities. -/

noncomputable section
namespace MigrationGeometry.RestartDuhamel.PrimitiveBounds
open _root_.MigrationGeometry.RestartDuhamel.Field
variable {h : ℝ}
set_option maxHeartbeats 1200000

theorem energy_flux {a : Spectrum h} {C B : ℝ}
    (ha : Flat a C) (hb : ‖a‖≤B) : Energy a (C*B) := by
  have cs : 0≤C := (norm_nonneg _).trans (ha 0)
  unfold Energy
  apply ((square_summable a).tsum_le_tsum _ ((abs_summable a).mul_left C)).trans
  · rw [tsum_mul_left,abs_total]
    exact mul_le_mul_of_nonneg_left hb cs
  · intro n
    rw [sq]
    exact mul_le_mul_of_nonneg_right (ha n) (norm_nonneg _)

theorem energy_split {x y : Spectrum h} {A B r : ℝ} (hr : 0<r)
    (hy : Energy y A) (hd : Energy (x-y) B) :
    Energy x ((1+1/r)*A + (1+r)*B) := by
  have s := (square_summable y).mul_left (1+1/r)
  have d := (square_summable (x-y)).mul_left (1+r)
  unfold Energy
  apply ((square_summable x).tsum_le_tsum _ (s.add d)).trans
  · rw [s.tsum_add d,tsum_mul_left,tsum_mul_left]
    exact add_le_add (mul_le_mul_of_nonneg_left hy (by positivity))
      (mul_le_mul_of_nonneg_left hd (by positivity))
  · intro n
    have e : ‖x n‖ ≤ ‖y n‖+‖(x-y) n‖ := by
      rw [add_comm]
      exact norm_le_norm_sub_add _ _
    apply (pow_le_pow_left₀ (norm_nonneg _) e 2).trans
    dsimp only
    field_simp
    nlinarith only [sq_nonneg (‖y n‖-r*‖(x-y) n‖)]

theorem static_second {w f : Spectrum h}
    (stat : Energy f 52000000) (tail : ‖w-f‖≤450) : Energy w 61000000 := by
  have cap : Flat (w-f) 450 :=
    fun n => (lp.norm_apply_le_norm (by norm_num) (w-f) n).trans tail
  exact le_trans (energy_split (by norm_num : (0:ℝ)<16) stat (energy_flux cap tail)) (by norm_num)

theorem static_square {v p : Spectrum h}
    (v1 : ‖v‖≤965) (vmax : Flat v 15)
    (p1 : ‖p‖≤965) (pmax : Flat p 15) (gap : ‖v-p‖≤13/10)
    (q1 : ‖product p p‖≤268000) (q2 : Energy (product p p) 83000000) :
    ‖product v v‖≤272000 ∧ Energy (product v v) 91000000 := by
  have plus := (norm_add_le ..).trans (add_le_add v1 p1)
  have cap : Flat (v+p) (15+15) := fun n =>
    (norm_add_le (v n) (p n)).trans (add_le_add (vmax n) (pmax n))
  have e : product v v - product p p = product (v+p) (v-p) := by
    apply ext_field
    intro t s
    simp only [field_product,field_sub,field_add]
    ring
  have a : ‖product v v-product p p‖≤(965+965)*(13/10) := by
    rw [e]
    exact product_bound plus gap
  have b : Flat (product v v-product p p) ((15+15)*(13/10)) := by
    rw [e]
    exact fun n => (flat_product cap _ n).trans
      (mul_le_mul_of_nonneg_left gap (by norm_num))
  constructor
  · linarith only [q1,a,norm_le_norm_sub_add (product v v) (product p p)]
  · exact le_trans (energy_split (by norm_num : (0:ℝ)<24) q2 (energy_flux b a)) (by norm_num)

end MigrationGeometry.RestartDuhamel.PrimitiveBounds
#print axioms MigrationGeometry.RestartDuhamel.PrimitiveBounds.static_square
#print axioms MigrationGeometry.RestartDuhamel.PrimitiveBounds.static_second
