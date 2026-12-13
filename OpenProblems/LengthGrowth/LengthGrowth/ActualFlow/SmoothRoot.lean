import LengthGrowth.ActualFlow.SmoothRows
import LengthGrowth.ActualFlow.SmoothSwap
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Two regularity rules for a nonvanishing parameter speed. The
positive square root is differentiated by its defining relation. -/

noncomputable section
open Set
open scoped ContDiff
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 850000

variable {n k : ℕ} {f g : ℝ → ℝ → ℝ}

namespace RowsAt

theorem inv (h : RowsAt n k f) (hp : ∀ t z, 0 < f t z) :
    RowsAt n k (fun t z => (f t z)⁻¹) := by
  have hu := h.space.inv hp
  have hc : JointOrder n (fun t z => (f t z)⁻¹) :=
    ContDiffOn.inv h.base (fun p _ => (hp p.1 p.2).ne')
  induction k with
  | zero => exact zero hu hc
  | succ k ih =>
    have hi := ih h.down
    refine next hu hc (((const n k (-1)).mul h.dz).mul (hi.mul hi)) ?_
    intro t z
    apply ((h.space.diff_at t z).inv (hp t z).ne').congr_deriv
    rw [div_eq_mul_inv,← inv_pow,sq]
    ring

theorem root (h : RowsAt n k (fun t z => (f t z)^2)) (hf : AllSpace f)
    (hp : ∀ t z, 0 < f t z) : RowsAt n k f := by
  have hc : JointOrder n f := by
    have hh := ContDiffOn.sqrt h.base (fun p _ => (sq_pos_of_pos (hp p.1 p.2)).ne')
    refine hh.congr ?_
    intro p _
    exact (Real.sqrt_sq (hp p.1 p.2).le).symm
  induction k with
  | zero => exact zero hf hc
  | succ k ih =>
    have hi := ih h.down
    refine next hf hc (((const n k (1/2)).mul h.dz).mul (hi.inv hp)) ?_
    intro t z
    have hd := (hf.diff_at t z).fun_pow 2
    have he : spatialD (fun t z => (f t z)^2) t z =
        (2:ℝ) * f t z * spatialD f t z := by
      unfold spatialD
      simpa [spatialD] using hd.deriv
    apply (hf.diff_at t z).congr_deriv
    rw [he]
    have hh := hp t z
    field_simp

end RowsAt
namespace SmoothRows

theorem space (h : SmoothRows n f) : AllSpace f := (h 0).space

theorem dz (h : SmoothRows n f) : SmoothRows n (spatialD f) := fun k => (h (k+1)).dz

theorem const (n : ℕ) (c : ℝ) : SmoothRows n (fun _ _ => c) := fun k => RowsAt.const n k c

theorem mul (h : SmoothRows n f) (u : SmoothRows n g) :
    SmoothRows n (fun t z => f t z * g t z) := fun k => (h k).mul (u k)

theorem add (h : SmoothRows n f) (u : SmoothRows n g) :
    SmoothRows n (fun t z => f t z + g t z) := fun k => (h k).add (u k)

theorem inv (h : SmoothRows n f) (hp : ∀ t z, 0 < f t z) :
    SmoothRows n (fun t z => (f t z)⁻¹) := fun k => (h k).inv hp

theorem root (h : SmoothRows n (fun t z => (f t z)^2)) (hf : AllSpace f)
    (hp : ∀ t z, 0 < f t z) : SmoothRows n f := fun k => (h k).root hf hp

end SmoothRows

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.SmoothRows.root
