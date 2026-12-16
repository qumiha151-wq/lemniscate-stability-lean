import Migration.TimeCalcOperations

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Time
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed SpectralCap Bigraded
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

namespace Block
variable {m n d : ℕ}

def series (a : Coeff m) (d : ℕ) : Block := ⟨m,d,Fast.constant radixBits 1 a⟩

def speed (a : Coeff m) (d : ℕ) : Block :=
  ⟨m,d,Fast.sum (fun i : Fin m => scalePair (-4*((i.val+1:ℕ):ℤ))
    (Compact.fastStep radixBits 1 m (Fast.val (a i.succ)) (i.val+1)))⟩

theorem series_spec (a : Coeff m) (hd : 0 < (d:ℝ)) :
    (series a d).Models (eval a d) := by
  refine ⟨hd,column 1 (numbers a),Fast.constant_eq ..,?_⟩
  have e (s : ℝ) : (d:ℝ)*eval a d s = data a s := mul_div_cancel₀ _ hd.ne'
  simp only [series,e]
  exact numeral _ _

theorem speed_spec (a : Coeff m) (hd : 0 < (d:ℝ)) :
    (speed a d).Models (deriv (eval a d)) := by
  refine ⟨hd,columnSpeed 1 (numbers a),?_,?_⟩
  · simp only [speed,columnSpeed,Fast.sum_eq,Fast.scale,Fast.step_eq,
      Compact.step_eq,numbers,Fast.scalar]
  · have e (s : ℝ) : (d:ℝ)*deriv (eval a d) s = deriv (data a) s := by
      rw [(derivative a d s).deriv,mul_div_cancel₀ _ hd.ne']
    simp only [speed,e]
    exact numeral_speed _ _

def mean (p : Piece n m) := factor 8 1 (series p.μ (scaleA^2))

theorem mean_spec (p : Piece n m) : (mean p).Models p.M := by
  have h : 0 < ((scaleA^2:ℕ):ℝ) := by rw [Nat.cast_pow];exact pow_pos scale_pos _
  apply ((series_spec p.μ h).factor 8 (d:=1) (by norm_num)).congr
  intro s
  simp only [eval,Piece.M,Nat.cast_pow,Int.cast_ofNat,Nat.cast_one,div_one,mul_div_assoc]

def interval (p : Piece n m) (a : Block) := a.factor p.d (2^50)

theorem Models.interval {a : Block} {f : ℝ → ℝ} (h : a.Models f) (p : Piece n m) :
    (Block.interval p a).Models (fun s => p.S*f s) := by
  apply (h.factor p.d (d:=2^50) (by positivity)).congr
  intro s
  simp only [Piece.S,Int.cast_natCast,Nat.cast_pow,Nat.cast_ofNat]

end Block

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Time
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Time.Block.series_spec
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Time.Block.speed_spec
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Time.Block.mean_spec
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Time.Block.Models.interval
