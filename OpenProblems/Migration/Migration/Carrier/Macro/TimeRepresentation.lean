import Migration.Carrier.Macro.Annihilation

/-! # Two uses of the primitive identity give continuous representing paths -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Macro

open Evolution
variable {a b : ℝ} {I : Type*} {A : I → I → Paths a b} {W : I → Form a b}

variable {l : a ≤ b} {S : I → Form a b} {w : I → Paths a b}

def Represents (l : a ≤ b) (W : I → Form a b) (w : I → Paths a b) :=
  ∀ j f, W j f = test l f (w j)

def profile (l : a ≤ b) (A : I → I → Paths a b) (S : I → Form a b)
    (j : I) : Paths a b := ∑' i, density l (A i j) (S i)

theorem profile_bound (s : Enough A S) (j : I) :
    ‖profile l A S j‖ ≤ (b-a)*(∑' i, ‖S i‖*‖A i j‖) := by
  apply (norm_tsum_le_tsum_norm (density_sum l (s j))).trans
  rw [← tsum_mul_left]
  refine (density_sum l (s j)).tsum_le_tsum ?_ ((s j).mul_left _)
  intro i
  exact (density_bound l (A i j) (S i)).trans_eq (by ring)

theorem Erases.read (e : Erases l A W) (u : Connects A W S) (j : I) (f : Paths a b) :
    W j f = S j (startTest l f) := (e.integral j f).unique (u j (startTest l f))

theorem Erases.represents (e : Erases l A W) (u : Connects A W S) (s : Enough A S) :
    Represents l W (profile l A S) := by
  intro j f
  have r : HasSum (fun i => density l (A i j) (S i)) (profile l A S j) :=
    (density_sum l (s j)).of_norm.hasSum
  apply (e.integral j f).unique
  apply ((test l f).hasSum r).congr_fun
  intro i
  rw [density_test]
  exact e.read u i _

end Macro

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Macro.profile_bound
#print axioms MigrationGeometry.Carrier.Macro.Erases.represents
