import Migration.PointScale

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

namespace ScaleTest
variable {F : ℕ → AngularPiece} {r : ℕ → ℝ → ℝ} (w : ScaleTest F r)
    {i : ℕ} {s : ℝ}
include w

theorem logarithm (hi : i ≤ 453) (hs : s ∈ Icc 0 (F i).S) :
    |(F i).logScale (input F i) s - (Real.log (r i s)-Real.log 8)| ≤ 1/10^8 := by
  have t := log_chain_uniform F 453 (E:=fun j u => Real.log (r j u)-Real.log 8)
    (b:=fun j => (2/10^11)/(F j).S) (by rw [w.start,sub_self])
    (fun j hj => by rw [w.join j hj]) (fun _ hj _ hu => (w.log_diff hj hu).differentiableAt)
    (fun _ hj _ hu => w.log_rate hj hu) hi hs
  rw [logScale,inherited,←logScale]
  apply t.trans
  have b (j : ℕ) : (2:ℝ)/10^11/(F j).S * (F j).S ≤ (2:ℝ)/10^11 := by
    rw [div_mul_cancel₀ _ (F j).size.ne']
  apply (Finset.sum_le_sum (fun j _ => b j)).trans
  simp [Finset.sum_const,nsmul_eq_mul];norm_num

omit w in
private theorem from_log {u v : ℝ} (p : 0 < v) (r : v ≤ 15)
    (e : |u - (Real.log v-Real.log 8)| ≤ 1/10^8) :
    |8*Real.exp u-v| ≤ 2/10^7 := by
  let x := u - (Real.log v-Real.log 8)
  have q : v*Real.exp x = 8*Real.exp u := by
    rw [show x=u+Real.log 8-Real.log v by unfold x;ring,
      Real.exp_sub,Real.exp_add,Real.exp_log p,Real.exp_log (by norm_num : (0:ℝ)<8)]
    field_simp
  obtain ⟨l,h⟩ := abs_le.mp (show |x| ≤ 1/10^8 from e)
  have a := Real.add_one_le_exp x
  have b := Real.add_one_le_exp (-x)
  rw [Real.exp_neg,←one_div,le_div_iff₀ (Real.exp_pos _)] at b
  have m : |Real.exp x-1| ≤ 12/10^9 := by
    have t := mul_le_mul_of_nonneg_right h (Real.exp_pos x).le
    exact abs_le.mpr ⟨by linarith only [l,a],by linarith only [t,b]⟩
  rw [←q,←mul_sub_one,abs_mul,abs_of_pos p]
  exact (mul_le_mul r m (abs_nonneg _) (by norm_num)).trans (by norm_num)

theorem actual (hi : i ≤ 453) (hs : s ∈ Icc 0 (F i).S) :
    |(F i).radius (input F i) s - r i s| ≤ 2/10^7 :=
  from_log (w.positive hi hs) ((w.band i hi s hs).2.trans (by norm_num)) (w.logarithm hi hs)

theorem admitted (hi : i ≤ 453) (hs : s ∈ Icc 0 (F i).S) :
    15/2 ≤ (F i).radius (input F i) s ∧ (F i).radius (input F i) s ≤ 15 := by
  obtain ⟨l,h⟩ := abs_le.mp (w.actual hi hs)
  obtain ⟨a,b⟩ := w.band i hi s hs
  constructor <;> linarith only [l,h,a,b]

theorem arrives : (path F 0).ρ 0 ≤ 87/10 := by
  have t := (abs_le.mp (w.actual (i:=0) (by decide) (s:=0) ⟨le_rfl,(F 0).size.le⟩)).2
  change (F 0).radius (input F 0) 0 ≤ _
  linarith only [t,w.last]

end ScaleTest

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.ScaleTest.logarithm
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.ScaleTest.actual
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.ScaleTest.admitted
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.ScaleTest.arrives
