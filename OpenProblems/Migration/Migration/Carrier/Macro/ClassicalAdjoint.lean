import Migration.Carrier.Macro.TimeAdjoint

/-! # A classical coefficientwise adjoint equation, including the endpoint values -/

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

def adj (A : I → I → Paths a b) (w : I → Paths a b) (j : I) : Paths a b :=
  ∑' i, A i j * w i

theorem transposed (s : ∀ j, Summable fun i => ‖w i‖*‖A i j‖) :
    Transposed A w (adj A w) := by
  intro j
  apply Summable.hasSum
  apply Summable.of_norm_bounded (s j)
  intro i
  rw [mul_comm ‖w i‖]
  exact norm_mul_le ..

structure Terminal (l : a ≤ b) (A : I → I → Paths a b) (w : I → Paths a b) : Prop where
  sum : Transposed A w (adj A w)
  left : ∀ j, liftPath l (w j) a = 0
  right : ∀ j, liftPath l (w j) b = 0
  deriv : ∀ j t, t ∈ Ioo a b →
    HasDerivAt (liftPath l (w j)) (-liftPath l (adj A w j) t) t

theorem Erases.terminal (h : a < b) (e : Erases h.le A W)
    (p : Represents h.le W w) (s : ∀ j, Summable fun i => ‖w i‖*‖A i j‖) :
    Terminal h.le A w where
  sum := transposed s
  left j := by
    rw [liftPath,projIcc_of_mem h.le (left_mem_Icc.mpr h.le)]
    exact (e.trace h p (transposed s) j).1
  right j := by
    rw [liftPath,projIcc_of_mem h.le (right_mem_Icc.mpr h.le)]
    exact (e.trace h p (transposed s) j).2.1
  deriv j t ht := by
    refine ((prim_d h.le (adj A w j) t).const_sub (prim h.le (adj A w j) b)
      ).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
    rw [liftPath,projIcc_of_mem h.le (Ioo_subset_Icc_self hx),e.end_eq h p (transposed s) j]
    rfl

theorem Erases.classical (h : a < b) (e : Erases h.le A W)
    (u : Enough A W) (s : Enough A (column A W))
    (v : ∀ j, Summable fun i => ‖profile h.le A (column A W) i‖*‖A i j‖) :
    Represents h.le W (profile h.le A (column A W)) ∧
    Terminal h.le A (profile h.le A (column A W)) :=
  ⟨e.represents u.connects s,e.terminal h (e.represents u.connects s) v⟩

end Macro

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Macro.Erases.classical
