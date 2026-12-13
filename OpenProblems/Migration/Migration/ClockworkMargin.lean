import Migration.ClockworkAlgebra

noncomputable section
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square
set_option maxHeartbeats 1200000

/-- A common loss bound for both rows of the shifted matrix. -/
def shiftCost (V H B : ℝ) : ℝ :=
  let e : ℝ := 4/100000
  let z := e*(2*V+e)
  e*(3/2)+7/4*z*H+(3/100)^2/2+e*(5/2)+
    z*(5/4*((V+e)^2+V^2)+7/2*B+49/16*z)

private theorem bracket_bound (v u b V B z : ℝ)
    (hv : |v| ≤ V+4/100000) (hu : |u| ≤ V)
    (hb : |b| ≤ B) (hz : |v^2-u^2| ≤ z) :
    |5/4*(v^2+u^2)-7/2*b-49/16*(v^2-u^2)| ≤
      5/4*((V+4/100000)^2+V^2)+7/2*B+49/16*z := by
  apply (abs_sub ..).trans
  refine add_le_add ((abs_sub ..).trans (add_le_add ?_ ?_)) ?_
  · rw [abs_of_nonneg (by positivity : 0 ≤ (5:ℝ)/4*(v^2+u^2))]
    exact mul_le_mul_of_nonneg_left (add_le_add (sq_le_sq' (abs_le.mp hv).1
      (abs_le.mp hv).2) (sq_le_sq' (abs_le.mp hu).1 (abs_le.mp hu).2)) (by norm_num)
  · rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<7/2)]
    exact mul_le_mul_of_nonneg_left hb (by norm_num)
  · rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<49/16)]
    exact mul_le_mul_of_nonneg_left hz (by norm_num)

theorem stable_margin (v w u t j a b c da db dc V H B m : ℝ)
    (ref0 : |m01 u t db c b a| + m ≤ m00 u t dc b)
    (ref1 : |m01 u t db c b a| + m ≤ m11 u da b a)
    (hv : |v-u| ≤ 4/100000) (hw : |w-t| ≤ 3/100) (hu : |u| ≤ V)
    (ht : |t| ≤ 3/2) (hj : |j| ≤ 5/2) (ha : |a| ≤ H) (hb : |b| ≤ B)
    (hV : V ≤ 2) (hm : shiftCost V H B ≤ m) :
    margin v w a (b+7/4*(v^2-u^2)) (c+(v-u)*t) da
      (db+7/2*(v*w-u*t)) (dc+(w-t)*t+(v-u)*j) := by
  let e : ℝ := 4/100000
  let z := e*(2*V+e)
  let R := 5/4*((V+e)^2+V^2)+7/2*B+49/16*z
  change e*(3/2)+7/4*z*H+(3/100)^2/2+e*(5/2)+z*R ≤ m at hm
  have ep : 0 ≤ e := by unfold e; norm_num
  have vp := (abs_nonneg u).trans hu
  have bp := (abs_nonneg b).trans hb
  have zp : 0 ≤ z := by unfold z; positivity
  have vv : |v| ≤ V+e := by
    have hh := (abs_add_le u (v-u)).trans (add_le_add hu hv)
    rwa [add_sub_cancel] at hh
  have dz : |v^2-u^2| ≤ z := by
    rw [show v^2-u^2 = (v-u)*(v+u) by ring,abs_mul]
    have eq : |v+u| ≤ 2*V+e :=
      (abs_add_le ..).trans (by linarith only [vv,hu])
    exact mul_le_mul hv eq (abs_nonneg _) ep
  have off : |(v-u)*t-7/4*(v^2-u^2)*a| ≤ e*(3/2)+7/4*z*H := by
    apply (abs_sub ..).trans
    rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<7/4)]
    exact add_le_add (mul_le_mul hv ht (abs_nonneg _) ep)
      (mul_le_mul (mul_le_mul_of_nonneg_left dz (by norm_num)) ha (abs_nonneg _) (by positivity))
  apply shifted_margin v w u t j a b c da db dc m ref0 ref1
  · have quad : (w-t)^2 ≤ (3/100:ℝ)^2 := by
      rw [← sq_abs (w-t)]
      exact pow_le_pow_left₀ (abs_nonneg _) hw 2
    have lin : -((v-u)*j) ≤ e*(5/2) := by
      apply (neg_le_abs ..).trans
      rw [abs_mul]
      exact mul_le_mul hv hj (abs_nonneg _) ep
    have rem : -((v^2-u^2)*(5/4*(v^2+u^2)-7/2*b-49/16*(v^2-u^2))) ≤ z*R := by
      apply (neg_le_abs ..).trans
      rw [abs_mul]
      exact mul_le_mul dz (bracket_bound v u b V B z vv hu hb dz) (abs_nonneg _) zp
    linarith only [off,quad,lin,rem,hm]
  · have small : z ≤ (3/100:ℝ)^2/2+e*(5/2) := by
      unfold z e
      linarith only [hV]
    have tail : 0 ≤ z*R := by unfold R; positivity
    linarith only [off,small,tail,hm,(neg_le_abs (v^2-u^2)).trans dz]

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square.stable_margin
