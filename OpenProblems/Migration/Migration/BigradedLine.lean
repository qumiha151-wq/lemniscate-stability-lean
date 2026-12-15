import Migration.BigradedSpaceTime

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.Bigraded
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed SpectralCap
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

/-- The value of a symmetric Laurent polynomial in the time
variable, written as a first-kind Chebyshev expansion. -/
def line {m : ℕ} (a : Fin (m+1) → ℝ) (s : ℝ) :=
  a 0 + ∑ i : Fin m, 2*pathCheb (i.val+1) (1-2*s)*a i.succ

def column (W : ℕ) {m : ℕ} (a : Fin (m+1) → Pair) :=
  pairAdd (place W m (a 0))
    (gather (fun i : Fin m => mode W m (i.val+1) (a i.succ)))

theorem column_value {W d m : ℕ} {t x s : ℝ} {k : ℤ}
    {a : Fin (m+1) → Pair} {b : Fin (m+1) → ℝ}
    (h : ∀ i, Codes W t x k 0 d (a i) (b i:ℂ)) (c : Real.cos t = 1-2*s) :
    Codes W t x k m d (column W a) (line b s:ℂ) := by
  have r (i : Fin m) : Codes W t x k m d (mode W m (i.val+1) (a i.succ))
      (((2:ℝ)*pathCheb (i.val+1) (1-2*s)*b i.succ:ℝ):ℂ) := by
    rw [←c,Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_ofNat]
    exact (h i.succ).cosine (show i.val+1 ≤ m by omega)
  rw [column,line,Complex.ofReal_add]
  exact ((h 0).delayed m).plus (Codes.join (f:=fun i : Fin m => mode W m (i.val+1) (a i.succ))
    (g:=fun i => 2*pathCheb (i.val+1) (1-2*s)*b i.succ) r)

def lineSpeed {m : ℕ} (a : Fin (m+1) → ℝ) (s : ℝ) :=
  ∑ i : Fin m, -4*((i.val+1:ℕ):ℝ)*second (1-2*s) (i.val+1)*a i.succ

theorem line_deriv {m : ℕ} (a : Fin (m+1) → ℝ) (s : ℝ) :
    HasDerivAt (line a) (lineSpeed a s) s := by
  have d := ((hasDerivAt_id' s).const_mul (2:ℝ)).const_sub 1
  have f (i : Fin m) : HasDerivAt (fun u => 2*pathCheb (i.val+1) (1-2*u)*a i.succ)
      (-4*((i.val+1:ℕ):ℝ)*second (1-2*s) (i.val+1)*a i.succ) s := by
    exact ((((path_deriv (1-2*s) (i.val+1)).comp s d).const_mul 2).mul_const
      (a i.succ)).congr_deriv (by ring)
  exact (HasDerivAt.fun_sum (u:=Finset.univ) (fun i _ => f i)).const_add _

def columnSpeed (W : ℕ) {m : ℕ} (a : Fin (m+1) → Pair) :=
  gather (fun i : Fin m => pairScale (-4*((i.val+1:ℕ):ℤ)) (slopes W m (a i.succ) (i.val+1)))

theorem column_speed {W d m : ℕ} {t x s : ℝ} {k : ℤ}
    {a : Fin (m+1) → Pair} {b : Fin (m+1) → ℝ}
    (h : ∀ i, Codes W t x k 0 d (a i) (b i:ℂ)) (c : Real.cos t = 1-2*s) :
    Codes W t x k m d (columnSpeed W a) (lineSpeed b s:ℂ) := by
  unfold lineSpeed columnSpeed
  apply Codes.join
  intro i
  have y := ((h i.succ).slope (show i.val+1 ≤ m by omega)).scale (-4*((i.val+1:ℕ):ℤ))
  rw [c] at y
  convert y using 1
  push_cast
  ring

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.Bigraded
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.Bigraded.column_value
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.Bigraded.line_deriv
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.Bigraded.column_speed
