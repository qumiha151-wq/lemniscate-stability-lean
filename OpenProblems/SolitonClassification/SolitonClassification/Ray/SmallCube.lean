import SolitonClassification.Ray.GridSample

/-! # A simultaneous approximate zero using the mesh of the cubical grid -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

namespace Cube
variable {ι : Type}
variable {N : ℕ} {x y : Grid ι} {F : Space ι → Space ι}

theorem sign_dist (h : 0<N) (p : Signs F) {i : ι} (k : point N x∈unit ι) (b : point N y∈unit ι)
    (w : paint N F i y≠paint N F i x) :
    ‖F (point N x) i‖≤dist (F (point N x) i) (F (point N y) i) := by
  rw [Real.dist_eq,Real.norm_eq_abs]
  rcases color h p k i with ⟨a,r⟩|⟨a,r⟩ <;> rcases color h p b i with ⟨c,t⟩|⟨c,t⟩
  · exact (w (c.trans a.symm)).elim
  · rw [abs_of_nonpos r,abs_of_nonpos (sub_nonpos.mpr (r.trans t))]
    linarith
  · rw [abs_of_nonneg r,abs_of_nonneg (sub_nonneg.mpr (t.trans r))]
    linarith
  · exact (w (c.trans a.symm)).elim

variable [Fintype ι]

theorem adjacent (h : 0<N) (b : ∀ j, y j=x j ∨ y j=x j+1) :
    dist (point N x) (point N y)≤1/(N:ℝ) := by
  apply (dist_pi_le_iff (by positivity)).mpr
  intro j
  rw [Real.dist_eq,point,point,←sub_div,abs_div,abs_of_nonneg (show (0:ℝ) ≤ N from Nat.cast_nonneg N)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  rcases b j with v|v <;> simp [v]

theorem approx_zero (h : 0<N) (p : Signs F) {ε : ℝ} (e : 0<ε)
    (r : ∀ u∈unit ι, ∀ v∈unit ι, dist u v≤1/(N:ℝ) → dist (F u) (F v)<ε) :
    ∃ u∈unit ι, ‖F u‖≤ε := by
  classical
  obtain ⟨z,b,k⟩ := multicolor (paint_faces h F)
  have a := point_mem h (fun i => (b i).le)
  refine ⟨_,a,(pi_norm_le_iff_of_nonneg e.le).mpr ?_⟩
  intro i
  obtain ⟨v,f,t⟩ := k i
  have u : point N v ∈ unit ι := point_mem h fun j => by rcases t j with m|m <;> have := b j <;> omega
  exact (sign_dist h p a u f).trans ((dist_le_pi_dist _ _ _).trans (r _ a _ u (adjacent h t)).le)

end Cube

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Cube.approx_zero
