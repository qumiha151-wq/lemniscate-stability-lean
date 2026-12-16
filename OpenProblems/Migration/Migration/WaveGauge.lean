import Migration.WaveSecond

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff RealInnerProductSpace
open MigrationGeometry.Wave.Plane.Inverse
namespace MigrationGeometry.Wave.Plane.Tip
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

variable {p : Base} {v : ℝ → ℂ} {K : ℝ}

theorem standard (a : Axes p) (x : ℝ) :
    2 * scal (p.G x) (B p v x) - Real.cos x * (v x).re * p.M x = -DN p v x := by
  simp only [B,DN,scal,a.gr,a.gi]
  ring

namespace Load
variable (l : Load p v K) (x : ℝ)
include l

theorem first : ‖deriv (A p v) x‖ ≤ (4*Real.pi+1)*K := by
  rw [(l.dA x).deriv]
  apply (norm_sub_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs]
  have c := (strip (Real.abs_cos_le_one x)).trans ((Complex.abs_re_le_norm _).trans (l.bound x))
  apply (add_le_add (l.Bbound x) ((mul_le_of_le_one_right (abs_nonneg _) (l.upper x)).trans c)).trans
  exact le_of_eq (by ring)

theorem second : ‖deriv (B p v) x‖ ≤ (4*Real.pi+2)*K := by
  rw [(l.dB x).deriv]
  apply (norm_add_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs]
  have c := (strip (Real.abs_cos_le_one x)).trans ((Complex.abs_re_le_norm _).trans (l.bound x))
  apply (add_le_add (norm_sub_le _ _) le_rfl).trans
  rw [norm_neg]
  apply (add_le_add (add_le_add (l.Abound x) (l.bound x))
    ((mul_le_of_le_one_right (abs_nonneg _) (sizeX l.toAxes x)).trans c)).trans
  exact le_of_eq (by ring)

theorem gauge :
    U p v x - ratio p v x • p.G x = A p v x ∧
    W p v x + ratio p v x • p.X x = B p v x ∧
    scalar p v x + deriv (ratio p v) x = Real.cos x * (v x).re ∧
    2 * scal (p.G x) (B p v x) - Real.cos x * (v x).re * p.M x =
      -deriv (fun z => p.M z * ratio p v z) x ∧
    ‖deriv (A p v) x‖ ≤ (4*Real.pi+1)*K ∧
    ‖deriv (B p v) x‖ ≤ (4*Real.pi+2)*K := by
  have eq : (fun z => p.M z * ratio p v z) = N p v := by
    funext z
    rw [ratio,mul_div_cancel₀ _ (p.positive z).ne']
  rw [U,W,scalar,add_sub_cancel_right,sub_add_cancel,(l.dr x).deriv,sub_add_cancel,eq,(l.dN x).deriv]
  exact ⟨rfl,rfl,rfl,standard l.toAxes x,l.first x,l.second x⟩
end Load

end MigrationGeometry.Wave.Plane.Tip
#print axioms MigrationGeometry.Wave.Plane.Tip.Load.gauge
