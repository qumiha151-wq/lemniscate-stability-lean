import Migration.Carrier.Macro.TimeSeparation

/-! # Weak adjoint identities on columns with arbitrary endpoints -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 60000
set_option backward.isDefEq.respectTransparency false
namespace Macro

open Evolution
variable {a b : ℝ} {I : Type*} {A : I → I → Paths a b} {W : I → Form a b}

/-- The primal differential expression has the convention y' - A y.
Each column can be tested with a constant and with the primitive of any path. -/
structure Erases (l : a ≤ b) (A : I → I → Paths a b) (W : I → Form a b) : Prop where
  const : ∀ j, HasSum (fun i => W i (A i j)) 0
  integral : ∀ j f, HasSum (fun i => W i (startTest l f * A i j)) (W j f)

def Enough (A : I → I → Paths a b) (W : I → Form a b) :=
  ∀ j, Summable (fun i => ‖W i‖ * ‖A i j‖)

def Connects (A : I → I → Paths a b) (W S : I → Form a b) :=
  ∀ j f, HasSum (fun i => W i (f * A i j)) (S j f)

def productForm (W : Form a b) (f : Paths a b) : Form a b :=
  W.comp (ContinuousLinearMap.mul ℂ (Paths a b) f)

theorem productForm_apply (W : Form a b) (f g : Paths a b) :
    productForm W g f = W (f*g) := by
  change W (g*f) = _
  rw [mul_comm]

theorem productForm_bound (W : Form a b) (g : Paths a b) :
    ‖productForm W g‖ ≤ ‖W‖*‖g‖ := by
  refine (productForm W g).opNorm_le_bound (mul_nonneg (norm_nonneg W)
    (norm_nonneg g)) fun f => ?_
  rw [productForm_apply,mul_assoc,mul_comm ‖g‖]
  exact (W.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_mul_le ..) (norm_nonneg W))

def column (A : I → I → Paths a b) (W : I → Form a b) (j : I) : Form a b :=
  ∑' i, productForm (W i) (A i j)

theorem Enough.series (s : Enough A W) (j : I) :
    Summable (fun i => ‖productForm (W i) (A i j)‖) :=
  (s j).of_nonneg_of_le (fun i => norm_nonneg (productForm (W i) (A i j)))
    (fun i => productForm_bound (W i) (A i j))

theorem apply_series {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (P : I → E →L[ℂ] ℂ) (s : Summable fun i => ‖P i‖) (x : E)
    (z : I → ℂ) (e : ∀ i, z i = P i x) :
    HasSum z ((∑' i, P i) x) := by
  have w : HasSum P (∑' i, P i) := s.of_norm.hasSum
  exact ((ContinuousLinearMap.apply ℂ ℂ x).hasSum w).congr_fun e

theorem Enough.connects (s : Enough A W) : Connects A W (column A W) :=
  fun j f => apply_series (fun i => productForm (W i) (A i j)) (s.series j) f
    (fun i => W i (f * A i j)) fun i => (productForm_apply (W i) f (A i j)).symm

end Macro

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Macro.Enough.connects
