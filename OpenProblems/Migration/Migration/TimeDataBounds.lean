import Migration.BandTestFinal

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Time
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed SpectralCap Bigraded
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

abbrev Coeff (m : ℕ) := Fin (m+1) → ℤ

def addAll : {m : ℕ} → (Fin m → ℤ) → ℤ
  | 0,_ => 0
  | _+1,f => f 0 + addAll (fun i => f i.succ)

theorem add_eq {m : ℕ} (a : Fin m → ℤ) : addAll a = ∑ i, a i := by
  induction m with
  | zero => rw [addAll,Fin.sum_univ_zero]
  | succ m h => rw [addAll,h,Fin.sum_univ_succ]

variable {m : ℕ}

def spread (a : Coeff m) := addAll (fun i : Fin m => 2*|a i.succ|)
def lo (a : Coeff m) := a 0 - spread a
def hi (a : Coeff m) := a 0 + spread a
def size (a : Coeff m) := |a 0| + spread a

def eval (a : Coeff m) (d : ℕ) (s : ℝ) := data a s/(d:ℝ)

theorem cheb (j : ℕ) {s : ℝ} (hs : s ∈ Icc 0 1) : |pathCheb j (1-2*s)| ≤ 1 := by
  have h : Real.cos (Real.arccos (1-2*s)) = 1-2*s :=
    Real.cos_arccos (by linarith only [hs.2]) (by linarith only [hs.1])
  rw [←h,pathCheb_cos]
  exact Real.abs_cos_le_one _

theorem oscillation (a : Coeff m) {s : ℝ} (hs : s ∈ Icc 0 1) :
    |data a s-(a 0:ℝ)| ≤ (spread a:ℝ) := by
  rw [data,line,add_sub_cancel_left,spread,add_eq,Int.cast_sum]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),Int.cast_mul,Int.cast_ofNat,Int.cast_abs]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (by norm_num) (cheb _ hs)) (abs_nonneg _)

theorem box (a : Coeff m) {s : ℝ} (hs : s ∈ Icc 0 1) :
    (lo a:ℝ) ≤ data a s ∧ data a s ≤ (hi a:ℝ) := by
  rw [lo,hi,Int.cast_add,Int.cast_sub]
  obtain ⟨h,k⟩ := abs_le.mp (oscillation a hs)
  exact ⟨by linarith only [h],by linarith only [k]⟩

theorem total (a : Coeff m) {s : ℝ} (hs : s ∈ Icc 0 1) :
    |data a s| ≤ (size a:ℝ) := by
  rw [size,Int.cast_add,Int.cast_abs]
  have t := abs_sub_le (data a s) (a 0:ℝ) 0
  rw [sub_zero,sub_zero] at t
  linarith only [t,oscillation a hs]

theorem derivative (a : Coeff m) (d : ℕ) (s : ℝ) :
    HasDerivAt (eval a d) (deriv (data a) s / d) s :=
  ((line_deriv (fun i => (a i:ℝ)) s).differentiableAt.hasDerivAt).div_const _

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Time
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Time.add_eq
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Time.oscillation
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Time.box
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Time.total
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Time.derivative
