import Migration.ClockworkFinal

noncomputable section
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square
set_option maxHeartbeats 900000

/-- One margin suffices for the entire family. The square displacement
is bounded before the product terms are estimated. -/
theorem uniform_margin (v w u t j a b c da db dc : ℝ)
    (ref0 : |m01 u t db c b a| + 1/250 ≤ m00 u t dc b)
    (ref1 : |m01 u t db c b a| + 1/250 ≤ m11 u da b a)
    (hv : |v-u| ≤ 2/100000) (hw : |w-t| ≤ 19/1000) (hu : |u| ≤ 7/4)
    (ht : |t| ≤ 3/2) (hj : |j| ≤ 5/2) (ha : |a| ≤ 8) (hb : |b| ≤ 7) :
    margin v w a (b+7/4*(v^2-u^2)) (c+(v-u)*t) da
      (db+7/2*(v*w-u*t)) (dc+(w-t)*t+(v-u)*j) := by
  have vv : |v| ≤ (7:ℝ)/4 + 2/100000 := by
    have h := (abs_add_le u (v-u)).trans (add_le_add hu hv)
    rwa [add_sub_cancel] at h
  have dz : |v^2-u^2| ≤ 71/1000000 := by
    rw [show v^2-u^2 = (v-u)*(v+u) by ring, abs_mul]
    have plus := (abs_add_le v u).trans (add_le_add vv hu)
    exact (mul_le_mul hv plus (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have off : |(v-u)*t-7/4*(v^2-u^2)*a| ≤ 1024/1000000 := by
    apply (abs_sub ..).trans
    rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<7/4)]
    exact (add_le_add (mul_le_mul hv ht (abs_nonneg _) (by norm_num))
      (mul_le_mul (mul_le_mul_of_nonneg_left dz (by norm_num : (0:ℝ)≤7/4))
        ha (abs_nonneg _) (by norm_num))).trans (by norm_num)
  apply shifted_margin v w u t j a b c da db dc (1/250) ref0 ref1
  · have quad := sq_le_sq' (abs_le.mp hw).1 (abs_le.mp hw).2
    have lin : -((v-u)*j) ≤ 2/100000*(5/2) := by
      apply (neg_le_abs ..).trans
      rw [abs_mul]
      exact mul_le_mul hv hj (abs_nonneg _) (by norm_num)
    have bracket : |5/4*(v^2+u^2)-7/2*b-49/16*(v^2-u^2)| ≤ 35 := by
      apply (abs_sub ..).trans
      apply le_trans (add_le_add (abs_sub ..) le_rfl)
      rw [abs_of_nonneg (by positivity : 0 ≤ (5:ℝ)/4*(v^2+u^2)),
        abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<7/2),
        abs_of_pos (by norm_num : (0:ℝ)<49/16)]
      linarith only [hb,dz,sq_le_sq' (abs_le.mp vv).1 (abs_le.mp vv).2,
        sq_le_sq' (abs_le.mp hu).1 (abs_le.mp hu).2]
    have rem := (neg_le_abs _).trans (show
        |(v^2-u^2)*(5/4*(v^2+u^2)-7/2*b-49/16*(v^2-u^2))| ≤ 71/1000000*35 by
      rw [abs_mul]
      exact mul_le_mul dz bracket (abs_nonneg _) (by norm_num))
    linarith only [off,quad,lin,rem]
  · linarith only [off,(neg_le_abs (v^2-u^2)).trans dz]

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square.uniform_margin
