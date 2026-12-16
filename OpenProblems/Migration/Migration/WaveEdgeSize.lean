import Migration.WaveEdgeJet

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff RealInnerProductSpace
open MigrationGeometry.Wave.Plane.Inverse
namespace MigrationGeometry.Wave.Plane.Tip
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

variable {p : Base} {v : ℝ → ℂ} {K : ℝ}

structure Load (p : Base) (v : ℝ → ℂ) (K : ℝ) : Prop extends Inputs p v where
  bound : ∀ x, ‖v x‖ ≤ K

namespace Load
variable (l : Load p v K)
include l

theorem nonneg : 0 ≤ K := (norm_nonneg _).trans (l.bound 0)

theorem basic (x : ℝ) : |tangent p v x| ≤ K ∧ |my p v x| ≤ K := by
  have w : ‖p.G x * v x‖ ≤ K := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (l.upper x)).trans (l.bound x)
  refine ⟨?_,(Complex.abs_im_le_norm _).trans w⟩
  have g := lagrange (p.G x) (v x)
  rw [sq,sq,← mul_pow,← norm_mul] at g
  apply le_trans _ w
  unfold tangent
  nlinarith only [g,sq_nonneg (area (p.G x) (v x)), norm_nonneg (p.G x * v x),
    sq_abs (scal (p.G x) (v x))]

theorem qbound (x : ℝ) : |q p v x| ≤ Real.pi*K := by
  have g : Function.Periodic p.G T := p.periodic
  have t : Function.Periodic (tangent p v) T := by intro z; unfold tangent; rw [l.per,g]
  exact adjust_bound (smooth_tangent p l.sm).continuous t l.mom.1 (fun z => (l.basic z).1) x

theorem Zbound (x : ℝ) : |Z p v x| ≤ Real.pi*K := by
  apply within_pi l.perZ ⟨0,start _⟩ l.dZ _ x
  intro z
  have b := (l.basic z).2
  rw [my,Complex.mul_im,l.gr,l.gi] at b
  convert b using 2
  ring

theorem Hbound (x : ℝ) : |H p v x| ≤ Real.pi*K := by
  apply within_pi l.perH ⟨0,by simp [H]⟩ l.dH _ x
  intro z
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one z)).trans
    ((Complex.abs_im_le_norm _).trans (l.bound z))

theorem Jbound (x : ℝ) : |J p v x| ≤ 2*(Real.pi*K) := by
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_pos p.pos,two_mul]
  exact add_le_add (l.qbound x)
    ((mul_le_of_le_one_left (abs_nonneg _) l.top).trans (l.Hbound x))

end Load

end MigrationGeometry.Wave.Plane.Tip
#print axioms MigrationGeometry.Wave.Plane.Tip.Load.qbound
#print axioms MigrationGeometry.Wave.Plane.Tip.Load.Hbound
#print axioms MigrationGeometry.Wave.Plane.Tip.Load.Jbound
#print axioms MigrationGeometry.Wave.Plane.Tip.Load.Zbound
