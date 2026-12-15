import Migration.TimeDataBounds

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Time
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed SpectralCap Bigraded
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {m : ℕ}

def value (a : Coeff m) (b : ℤ) := a 0+addAll (fun i : Fin m => 2*b^(i.val+1)*a i.succ)

theorem cheb_right (j : ℕ) : pathCheb j 1 = 1 := by
  simpa using pathCheb_cos j 0

theorem cheb_left (j : ℕ) : pathCheb j (-1) = (-1:ℝ)^j := by
  induction j using Nat.twoStepInduction with
  | zero => simp [pathCheb]
  | one => simp [pathCheb]
  | more j a b => simp only [pathCheb,a,b,pow_succ];ring

theorem at_zero (a : Coeff m) : data a 0 = (value a 1:ℝ) := by
  simp only [data,line,value,add_eq,mul_zero,sub_zero,cheb_right,one_pow,
    Int.cast_add,Int.cast_sum,Int.cast_mul,Int.cast_ofNat,Int.cast_one]

theorem at_one (a : Coeff m) : data a 1 = (value a (-1):ℝ) := by
  simp only [data,line,value,add_eq,show (1:ℝ)-2*1= -1 by norm_num,cheb_left,
    Int.cast_add,Int.cast_sum,Int.cast_mul,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_pow]

theorem interpolation (j : ℕ) (s : ℝ) :
    pathCheb (j+2) (1-2*s) =
      s*pathCheb (j+2) (-1)+(1-s)*pathCheb (j+2) 1+pathWeight j (1-2*s) := by
  have a := pathWeight_end j
  have b := pathWeight_start j
  unfold pathWeight at a b ⊢
  by_cases c : j%2=0
  · simp only [if_pos c] at a b ⊢
    linear_combination -s*a - (1-s)*b
  · simp only [if_neg c] at a b ⊢
    linear_combination -s*a - (1-s)*b

theorem split (a : Coeff (m+1)) (s : ℝ) :
    data a s =
      a 0 + 2*(1-2*s)*(a (0:Fin (m+1)).succ:ℝ) +
      ∑ j : Fin m, 2*pathCheb (j.val+2) (1-2*s)*(a j.succ.succ:ℝ) := by
  rw [data,line,Fin.sum_univ_succ]
  simp only [Fin.val_zero,zero_add,pathCheb,Fin.val_succ,add_assoc]

theorem between (a : Coeff (m+1)) (s : ℝ) :
    data a s = s*(value a (-1):ℝ)+(1-s)*(value a 1:ℝ) +
      ∑ j : Fin m, 2*pathWeight j.val (1-2*s)*(a j.succ.succ:ℝ) := by
  rw [←at_one,←at_zero,split,split,split]
  simp only [show (1:ℝ)-2*1= -1 by norm_num,mul_zero,sub_zero,mul_add,Finset.mul_sum]
  have e : (∑ j : Fin m, 2*pathCheb (j.val+2) (1-2*s)*(a j.succ.succ:ℝ)) =
      (∑ j : Fin m, s*(2*pathCheb (j.val+2) (-1)*(a j.succ.succ:ℝ))) +
      (∑ j : Fin m, (1-s)*(2*pathCheb (j.val+2) 1*(a j.succ.succ:ℝ))) +
      (∑ j : Fin m, 2*pathWeight j.val (1-2*s)*(a j.succ.succ:ℝ)) := by
    rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [interpolation]
    ring
  rw [e]
  ring

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Time
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Time.at_zero
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Time.at_one
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Time.interpolation
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Time.between
