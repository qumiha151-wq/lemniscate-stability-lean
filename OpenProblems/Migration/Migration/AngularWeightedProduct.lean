import Migration.AngularFourthGain

noncomputable section
namespace MigrationGeometry.RestartDuhamel.Weighted
variable {h : ℝ}

def weight (j : ℕ) (n : ℤ) : ℝ := (1+|(n:ℝ)|)^j
def HasMoment (j : ℕ) (x : Spectrum h) : Prop := Summable (fun n => weight j n*‖x n‖)

theorem weight_nonneg (j : ℕ) (n : ℤ) : 0≤weight j n := by unfold weight; positivity

private theorem weight_split (j : ℕ) (n k : ℤ) : weight j n≤weight j k*weight j (n-k) := by
  have ineq : |(n:ℝ)|≤|(k:ℝ)|+|(n:ℝ)-(k:ℝ)| := by
    simpa only [add_sub_cancel] using (abs_add_le (k:ℝ) ((n:ℝ)-k))
  unfold weight
  rw [Int.cast_sub,←mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  nlinarith [mul_nonneg (abs_nonneg (k:ℝ)) (abs_nonneg ((n:ℝ)-k))]

private def reindex : ℤ×ℤ ≃ ℤ×ℤ where
  toFun z := (z.2,z.1-z.2)
  invFun z := (z.1+z.2,z.1)
  left_inv := by rintro ⟨n,k⟩; exact Prod.ext (by dsimp; omega) rfl
  right_inv := by rintro ⟨k,l⟩; exact Prod.ext rfl (by dsimp; omega)

theorem HasMoment.product {j : ℕ} {x y : Spectrum h} (a : HasMoment j x) (b : HasMoment j y) :
    HasMoment j (RestartDuhamel.product x y) := by
  let u := fun n => weight j n*‖x n‖
  let v := fun n => weight j n*‖y n‖
  have up (n : ℤ) : 0≤u n := mul_nonneg (weight_nonneg ..) (norm_nonneg _)
  have vp (n : ℤ) : 0≤v n := mul_nonneg (weight_nonneg ..) (norm_nonneg _)
  have grid : Summable (fun p : ℤ×ℤ => u p.2*v (p.1-p.2)) := reindex.summable_iff.mpr
    (show Summable (fun z : ℤ×ℤ => u z.1*v z.2) from a.mul_of_nonneg b up vp)
  have rows := (summable_prod_of_nonneg (fun z : ℤ×ℤ => mul_nonneg (up z.2) (vp (z.1-z.2)))).mp grid
  apply Summable.of_nonneg_of_le (fun n => mul_nonneg (weight_nonneg ..) (norm_nonneg _)) _ rows.2
  intro n
  have point (k : ℤ) : weight j n*(‖x k‖*‖y (n-k)‖) ≤ u k*v (n-k) := by
    dsimp only [u,v]
    calc
      _ ≤ (weight j k*weight j (n-k))*(‖x k‖*‖y (n-k)‖) :=
        mul_le_mul_of_nonneg_right (weight_split j n k) (by positivity)
      _ = _ := by ring
  have small := Summable.of_nonneg_of_le (fun k => mul_nonneg (weight_nonneg j n)
    (mul_nonneg (norm_nonneg (x k)) (norm_nonneg (y (n-k)))) ) point (rows.1 n)
  exact (mul_le_mul_of_nonneg_left (productMode_le x y n) (weight_nonneg ..)).trans (by
    rw [←tsum_mul_left]
    exact small.tsum_le_tsum point (rows.1 n))

theorem HasMoment.multiplier {j : ℕ} {x : Spectrum h} (a : HasMoment j x)
    (w : ℤ → ℂ) (hw : ∀n, ‖w n‖≤1) : HasMoment j (RestartDuhamel.multiplier w hw x) := by
  apply Summable.of_nonneg_of_le (fun n => mul_nonneg (weight_nonneg ..) (norm_nonneg _)) _ a
  intro n
  apply mul_le_mul_of_nonneg_left _ (weight_nonneg ..)
  change ‖w n • x n‖≤‖x n‖
  rw [norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hw n)

theorem HasMoment.add {j : ℕ} {x y : Spectrum h} (a : HasMoment j x) (b : HasMoment j y) :
    HasMoment j (x+y) := by
  apply Summable.of_nonneg_of_le (fun n => mul_nonneg (weight_nonneg ..) (norm_nonneg _)) _ (Summable.add a b)
  intro n
  exact (mul_le_mul_of_nonneg_left (norm_add_le (x n) (y n)) (weight_nonneg ..)).trans_eq (mul_add ..)

theorem HasMoment.scale {j : ℕ} {x : Spectrum h} (a : HasMoment j x) (c : ℝ) :
    HasMoment j (c • x) := by
  apply (Summable.mul_left ‖c‖ a).congr
  intro n
  change ‖c‖*(weight j n*‖x n‖)=weight j n*‖c • x n‖
  rw [norm_smul]
  ring

theorem HasMoment.angle_rhs {j : ℕ} {x : Spectrum h} (a : HasMoment j x) : HasMoment j (angleRhs x) := by
  have v := a.multiplier firstSymbol firstSmall
  have w := a.multiplier secondSymbol secondSmall
  have vv := v.product v
  exact ((vv.product w).scale _).add
    (v.product (((w.product w).add ((vv.product vv).scale _)).multiplier primitiveSymbol primitiveSmall))

end MigrationGeometry.RestartDuhamel.Weighted
#print axioms MigrationGeometry.RestartDuhamel.Weighted.HasMoment.angle_rhs
