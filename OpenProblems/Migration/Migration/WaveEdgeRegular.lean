import Migration.WaveEdgeSize

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff RealInnerProductSpace
open MigrationGeometry.Wave.Plane.Inverse
namespace MigrationGeometry.Wave.Plane.Tip
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

variable {p : Base} {v : ℝ → ℂ} {K : ℝ}

theorem strip {a u : ℝ} (h : |a| ≤ 1) : |a*u| ≤ |u| := by
  rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) h

theorem sin_bound (a : Axes p) (x : ℝ) : |Real.sin x| ≤ ‖p.G x‖ := by
  have h := Complex.abs_re_le_norm (p.G x)
  rwa [a.gr,abs_neg] at h

theorem normM (p : Base) (x : ℝ) : p.M x = ‖p.G x‖^2 := sq _

namespace Load
variable (l : Load p v K) (x : ℝ)
include l

theorem Abound : ‖A p v x‖ ≤ 4*Real.pi*K := by
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  simp only [A,neg_mul,abs_neg]
  apply (add_le_add le_rfl (abs_sub _ _)).trans
  rw [abs_neg]
  apply (add_le_add ((strip (Real.abs_cos_le_one x)).trans (l.Jbound x))
    (add_le_add ((strip (Real.abs_sin_le_one x)).trans (l.Hbound x))
      ((strip (Real.abs_cos_le_one x)).trans (l.Zbound x)))).trans
  exact le_of_eq (by ring)

theorem Bbound : ‖B p v x‖ ≤ 4*Real.pi*K := by
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  simp only [B,neg_mul]
  apply (add_le_add le_rfl (abs_add_le _ _)).trans
  rw [abs_neg]
  apply (add_le_add ((strip (Real.abs_sin_le_one x)).trans (l.Jbound x))
    (add_le_add ((strip (Real.abs_cos_le_one x)).trans (l.Hbound x))
      ((strip (Real.abs_sin_le_one x)).trans (l.Zbound x)))).trans
  exact le_of_eq (by ring)

end Load

end MigrationGeometry.Wave.Plane.Tip
#print axioms MigrationGeometry.Wave.Plane.Tip.Load.Abound
#print axioms MigrationGeometry.Wave.Plane.Tip.Load.Bbound
