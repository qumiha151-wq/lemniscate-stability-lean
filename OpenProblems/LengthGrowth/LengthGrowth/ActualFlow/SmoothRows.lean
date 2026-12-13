import LengthGrowth.ActualFlow.OdeSpatial

/-! Finite orders of joint regularity for spatial derivatives. Time
is restricted to the positive half line only in the joint estimate. -/

noncomputable section
open Set
open scoped ContDiff
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 850000

variable {n k : ℕ} {f g : ℝ → ℝ → ℝ}

def spatialD (f : ℝ → ℝ → ℝ) (t z : ℝ) := deriv (f t) z

def JointOrder (n : ℕ) (f : ℝ → ℝ → ℝ) :=
  ContDiffOn ℝ n (Function.uncurry f) (Ioi (0:ℝ) ×ˢ (univ : Set ℝ))

structure RowsAt (n k : ℕ) (f : ℝ → ℝ → ℝ) : Prop where
  space : AllSpace f
  joint : ∀ i, i ≤ k → JointOrder n (fun t => iteratedDeriv i (f t))

def SmoothRows (n : ℕ) (f : ℝ → ℝ → ℝ) := ∀ k, RowsAt n k f

theorem AllSpace.diff_at (h : AllSpace f) (t z : ℝ) :
    HasDerivAt (f t) (spatialD f t z) z :=
  ((h.smooth t).differentiable (by simp) z).hasDerivAt

namespace RowsAt
theorem base (h : RowsAt n k f) : JointOrder n f := by
  simpa only [iteratedDeriv_zero] using h.joint 0 (Nat.zero_le k)

theorem zero (hf : AllSpace f) (hc : JointOrder n f) : RowsAt n 0 f := by
  refine ⟨hf, ?_⟩
  intro i hi
  rw [Nat.eq_zero_of_le_zero hi]
  simpa only [iteratedDeriv_zero] using hc

theorem down (h : RowsAt n (k+1) f) : RowsAt n k f :=
  ⟨h.space, fun i hi => h.joint i (by omega)⟩

theorem dz (h : RowsAt n (k+1) f) : RowsAt n k (spatialD f) := by
  refine ⟨h.space.deriv,?_⟩
  intro i hi
  have he := h.joint (i+1) (by omega)
  simp only [iteratedDeriv_succ'] at he
  exact he

theorem next (hf : AllSpace f) (hc : JointOrder n f)
    (hg : RowsAt n k g) (hd : ∀ t z, HasDerivAt (f t) (g t z) z) :
    RowsAt n (k+1) f := by
  have he : ∀ t, deriv (f t) = g t := fun t => funext fun z => (hd t z).deriv
  refine ⟨hf,?_⟩
  rintro (_|i) hi
  · simpa only [iteratedDeriv_zero] using hc
  · simp only [iteratedDeriv_succ',he]
    exact hg.joint i (by omega)

theorem const (n k : ℕ) (c : ℝ) : RowsAt n k (fun _ _ => c) := by
  induction k generalizing c with
  | zero => exact zero (AllSpace.const c) contDiffOn_const
  | succ k ih =>
    exact next (AllSpace.const c) contDiffOn_const (ih 0) fun _ z => hasDerivAt_const z c

theorem add (h : RowsAt n k f) (u : RowsAt n k g) :
    RowsAt n k (fun t z => f t z + g t z) := by
  induction k generalizing f g with
  | zero => exact zero (h.space.add u.space) (ContDiffOn.add h.base u.base)
  | succ k ih =>
    exact next (h.space.add u.space) (ContDiffOn.add h.base u.base) (ih h.dz u.dz)
      fun t z => (h.space.diff_at t z).add (u.space.diff_at t z)

theorem mul (h : RowsAt n k f) (u : RowsAt n k g) :
    RowsAt n k (fun t z => f t z * g t z) := by
  induction k generalizing f g with
  | zero => exact zero (h.space.mul u.space) (ContDiffOn.mul h.base u.base)
  | succ k ih =>
    exact next (h.space.mul u.space) (ContDiffOn.mul h.base u.base)
      ((ih h.dz u.down).add (ih h.down u.dz))
      fun t z => (h.space.diff_at t z).mul (u.space.diff_at t z)

end RowsAt

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.RowsAt.mul
