import LengthGrowth.ActualFlow.SmoothFrenet
import LengthGrowth.ActualFlow.SmoothRoot
import LengthGrowth.ActualFlow.SmoothUpgrade

/-! A general regularity bootstrap for normal free elastic motion. No
estimate for a higher time derivative of the characteristic is used. -/

noncomputable section
open Set
open scoped ContDiff
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 850000

variable {n k : ℕ} {f g : ℝ → ℝ → ℝ}

open Filter Topology

def freeForce (K S : ℝ → ℝ → ℝ) (t z : ℝ) := S t z + (K t z)^3 / 2

variable {X Y θ K P S V : ℝ → ℝ → ℝ}
namespace FreeLoop
variable (h : FreeLoop X Y θ K P S V)
include h

theorem force_rows (hv : AllSpace (future V)) (hx : SmoothRows n (future X))
    (hy : SmoothRows n (future Y)) :
    SmoothRows n (fun t z => Real.cos (future θ t z)) ∧
    SmoothRows n (fun t z => Real.sin (future θ t z)) ∧
    SmoothRows n (freeForce (future K) (future S)) := by
  have hq : SmoothRows n (fun t z => (future V t z)^2) := by
    rw [h.future_sq]
    exact (hx.dz.mul hx.dz).add (hy.dz.mul hy.dz)
  have hi := (SmoothRows.root (f := future V) hq hv h.future_pos).inv h.future_pos
  have hc : SmoothRows n (fun t z => Real.cos (future θ t z)) := by
    rw [h.future_cos]
    exact hx.dz.mul hi
  have hs : SmoothRows n (fun t z => Real.sin (future θ t z)) := by
    rw [h.future_sin]
    exact hy.dz.mul hi
  have hk : SmoothRows n (future K) := by
    rw [h.future_k]
    exact ((hc.mul hs.dz).add ((SmoothRows.const n (-1)).mul (hs.mul hc.dz))).mul hi
  have hp : SmoothRows n (future P) := by
    rw [h.future_first]
    exact hk.dz.mul hi
  have hd : SmoothRows n (future S) := by
    rw [h.future_second]
    exact hp.dz.mul hi
  refine ⟨hc,hs,?_⟩
  have he : freeForce (future K) (future S) =
      fun t z => future S t z + (1/2)*(future K t z * future K t z * future K t z) := by
    funext t z
    unfold freeForce
    ring
  rw [he]
  exact hd.add ((SmoothRows.const n (1/2)).mul ((hk.mul hk).mul hk))

theorem joint_rows (hx : AllSpace (future X)) (hy : AllSpace (future Y))
    (hv : AllSpace (future V)) (m : ℕ) :
    SmoothRows m (future X) ∧ SmoothRows m (future Y) := by
  induction m with
  | zero => exact ⟨hx.start_rows,hy.start_rows⟩
  | succ m ih =>
    obtain ⟨hc,hs,hd⟩ := h.force_rows hv ih.1 ih.2
    constructor
    · apply smooth_upgrade ih.1 (hd.mul hs)
      intro t ht z
      simp only [freeForce,future_eq _ ht.le]
      apply (h.velocity t ht.le z).1.congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds ht] with r hr
      rw [future_eq _ (le_of_lt hr)]
    · apply smooth_upgrade ih.2 (((SmoothRows.const m (-1)).mul hd).mul hc)
      intro t ht z
      simp only [freeForce,future_eq _ ht.le,neg_one_mul]
      apply (h.velocity t ht.le z).2.congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds ht] with r hr
      rw [future_eq _ (le_of_lt hr)]

theorem joint_smooth (hx : AllSpace (future X)) (hy : AllSpace (future Y))
    (hv : AllSpace (future V)) :
    ContDiffOn ℝ ∞ (Function.uncurry X) (Ioi (0:ℝ) ×ˢ (univ : Set ℝ)) ∧
    ContDiffOn ℝ ∞ (Function.uncurry Y) (Ioi (0:ℝ) ×ˢ (univ : Set ℝ)) := by
  have hr := h.joint_rows hx hy hv
  constructor
  · apply (smooth_finish (fun n => (hr n).1)).congr
    intro p hp
    exact congrFun (future_eq X (le_of_lt hp.1)).symm p.2
  · apply (smooth_finish (fun n => (hr n).2)).congr
    intro p hp
    exact congrFun (future_eq Y (le_of_lt hp.1)).symm p.2

end FreeLoop

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.FreeLoop.joint_smooth
