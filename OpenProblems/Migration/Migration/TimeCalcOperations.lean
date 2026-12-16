import Migration.TimeCalcBlock

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Time
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed SpectralCap Bigraded
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

namespace Block
variable {a b : Block} {f g : ℝ → ℝ}

def times (a b : Block) : Block := ⟨a.m+b.m,a.d*b.d,timesPair a.code b.code⟩

def factor (k : ℤ) (d : ℕ) (a : Block) : Block := ⟨a.m,d*a.d,scalePair k a.code⟩

def lifted (a : Block) (m d : ℕ) :=
  scalePair d (Fast.align radixBits 1 0 (m-a.m) a.code)

def plus (a b : Block) : Block :=
  let m := max a.m b.m
  ⟨m,a.d*b.d,plusPair (a.lifted m b.d) (b.lifted m a.d)⟩

def minus (a b : Block) := plus a (factor (-1) 1 b)

namespace Models
variable (u : a.Models f) (v : b.Models g)

include u v in
theorem times : (a.times b).Models (fun s => f s*g s) := by
  obtain ⟨ha,p,ea,ca⟩ := u
  obtain ⟨hb,q,eb,cb⟩ := v
  refine ⟨?_,pairMul p q,?_,?_⟩
  · simp only [Block.times,Nat.cast_mul];exact mul_pos ha hb
  · rw [Fast.mul,ea,eb];rfl
  · have e (s : ℝ) : ((a.times b).d:ℝ)*(f s*g s) =
        (a.d:ℝ)*f s*((b.d:ℝ)*g s) := by simp only [Block.times,Nat.cast_mul];ring
    simp_rw [e]
    exact ca.mul cb

include u in
theorem factor (k : ℤ) {d : ℕ} (hd : 0 < (d:ℝ)) :
    (a.factor k d).Models (fun s => k/(d:ℝ)*f s) := by
  obtain ⟨ha,p,ea,ca⟩ := u
  refine ⟨?_,pairScale k p,?_,?_⟩
  · simp only [Block.factor,Nat.cast_mul];exact mul_pos hd ha
  · rw [Fast.scale,ea];rfl
  · have e (s : ℝ) : ((a.factor k d).d:ℝ)*(k/(d:ℝ)*f s) =
        (k:ℝ)*((a.d:ℝ)*f s) := by
      simp only [Block.factor,Nat.cast_mul]
      field_simp
    simp_rw [e]
    exact ca.scale k

include u in
theorem lift {m : ℕ} (h : a.m ≤ m) (d : ℕ) :
    ∃ p : Pair, summaryPair radixBits p = a.lifted m d ∧
      Cert 1 0 m p (fun s _ => (d:ℝ)*((a.d:ℝ)*f s)) := by
  obtain ⟨_,p,ea,ca⟩ := u
  refine ⟨pairScale d (pad 1 0 (m-a.m) p),?_,?_⟩
  · rw [Fast.scale,pad,Fast.shift,ea];rfl
  · simpa only [Int.cast_natCast] using
      (ca.align 0 (m-a.m) (n:=0) (l:=m) rfl (by omega)).scale d

include u v in
theorem plus : (a.plus b).Models (fun s => f s+g s) := by
  obtain ⟨p,ep,cp⟩ := u.lift (le_max_left a.m b.m) b.d
  obtain ⟨q,eq,cq⟩ := v.lift (le_max_right a.m b.m) a.d
  refine ⟨?_,pairAdd p q,?_,?_⟩
  · simp only [Block.plus,Nat.cast_mul];exact mul_pos u.1 v.1
  · rw [Fast.add,ep,eq];rfl
  · have e (s : ℝ) : ((a.plus b).d:ℝ)*(f s+g s) =
        (b.d:ℝ)*((a.d:ℝ)*f s)+(a.d:ℝ)*((b.d:ℝ)*g s) := by
      simp only [Block.plus,Nat.cast_mul];ring
    simp_rw [e]
    exact cp.sum cq

include u v in
theorem minus : (a.minus b).Models (fun s => f s-g s) :=
  (u.plus (v.factor (-1) (d:=1) (by norm_num))).congr (fun s => by simp [sub_eq_add_neg])

end Models
end Block

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Time
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Time.Block.Models.times
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Time.Block.Models.factor
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Time.Block.Models.lift
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Time.Block.Models.plus
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Time.Block.Models.minus
