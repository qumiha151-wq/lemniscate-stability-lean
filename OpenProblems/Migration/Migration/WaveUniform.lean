import Migration.WaveThin
import Migration.WaveDistance

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff RealInnerProductSpace
namespace MigrationGeometry.Wave.Plane
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

namespace Inverse
variable {p : Base} {v : ℝ → ℂ} {K : ℝ}

theorem terms (sm : ContDiff ℝ ∞ v) (per : Function.Periodic v T) (m : moments p v)
    (a : p.Aligned) (h : Size p v K) (x : ℝ) :
    |forward p v 0 x| ≤ Real.pi * (Real.pi * (p.δ*K)) ∧
    |q p v x| ≤ Real.pi * (p.δ*K) ∧ |int (mx p v) x| ≤ Real.pi * (p.δ*K) ∧
    |int (my p v) x| ≤ Real.pi * K := by
  have g : Function.Periodic p.G T := p.periodic
  have t : Function.Periodic (tangent p v) T := by intro z; unfold tangent; rw [per,g]
  have f : Function.Periodic (mx p v) T := by intro z; unfold mx; rw [per,g]
  have l : Function.Periodic (my p v) T := by intro z; unfold my; rw [per,g]
  have c := p.smooth.continuous.mul sm.continuous
  have c1 : Continuous (mx p v) := Complex.continuous_re.comp c
  have c2 : Continuous (my p v) := Complex.continuous_im.comp c
  have r := (smooth_tangent p sm).continuous
  have w (z : ℝ) := pointwise a h z
  unfold forward anchored
  rw [zero_add]
  exact ⟨forward_bound r t m.1 (fun z => (w z).1) x,
    adjust_bound r t m.1 (fun z => (w z).1) x,
    int_bound c1 f m.2.1 (fun z => (w z).2.1) x,int_bound c2 l m.2.2 (fun z => (w z).2.2) x⟩

theorem radial_bound (a : p.Aligned) (x : ℝ)
    (q0 : |q p v x| ≤ Real.pi * (p.δ*K))
    (x0 : |int (mx p v) x| ≤ Real.pi * (p.δ*K))
    (y0 : |int (my p v) x| ≤ Real.pi * K) :
    |radial p v 0 0 x| * ‖p.G x‖ ≤ 2 * Real.pi * K := by
  have g := norm_nonneg (p.G x)
  have t := mul_le_of_le_one_right (abs_nonneg (q p v x)) (a.upper x)
  have w : |p.cosine x * int (mx p v) x| * ‖p.G x‖ ≤ Real.pi * (p.δ*K) := by
    apply le_trans (mul_le_of_le_one_right (abs_nonneg _) (a.upper x))
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (p.bound_cosine x)).trans x0
  have z : |p.sine x * int (my p v) x| * ‖p.G x‖ ≤ 2*p.δ * (Real.pi*K) := by
    rw [abs_mul,mul_right_comm]
    exact mul_le_mul (Base.bound_sine a x) y0 (abs_nonneg _) (by linarith [p.pos])
  have d := mul_pos (by norm_num : (0:ℝ)<2) p.pos
  simp only [radial,zero_mul,add_zero,zero_add,abs_div,abs_of_pos d]
  rw [div_mul_eq_mul_div,div_le_iff₀ d]
  apply le_trans (mul_le_mul_of_nonneg_right (abs_sub _ _) g)
  rw [add_mul]
  apply le_trans (add_le_add_left (mul_le_mul_of_nonneg_right (abs_sub _ _) g) _)
  rw [add_mul]
  linarith only [t,q0,w,z]

theorem uniform (sm : ContDiff ℝ ∞ v) (per : Function.Periodic v T) (m : moments p v)
    (a : p.Aligned) (h : Size p v K) (x : ℝ) :
    ‖simple p v 0 0 0 x‖ ≤ (Real.pi^2 + 2*Real.pi) * K := by
  obtain ⟨b,qh,xh,yh⟩ := terms sm per m a h x
  have g := norm_pos_iff.mpr (p.regular x)
  have k : 0 ≤ K := (mul_nonneg_iff_of_pos_left Real.pi_pos).mp ((abs_nonneg _).trans yh)
  unfold simple Base.vector
  apply le_trans (norm_add_le _ _)
  rw [norm_smul,norm_smul,norm_mul,Complex.norm_I,one_mul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_div,abs_of_pos (p.positive x),Base.M,sq]
  have t : |forward p v 0 x| / ‖p.G x‖^2 * ‖p.G x‖ ≤ Real.pi^2 * K := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (pow_pos g 2),pow_two ‖p.G x‖]
    have r := mul_le_mul_of_nonneg_left (a.lower x) (mul_nonneg (sq_nonneg Real.pi) k)
    linarith only [mul_le_mul_of_nonneg_right b g.le,mul_le_mul_of_nonneg_right r g.le]
  linarith only [t,radial_bound a x qh xh yh]

theorem controlled_inverse (sm : ContDiff ℝ ∞ v) (per : Function.Periodic v T)
    (m : moments p v) (a : p.Aligned) (h : Size p v K) :
    ∃ f : Response p, Function.Periodic f.U T ∧ f.V = v ∧
      ∀ x, ‖f.U x‖ ≤ (Real.pi^2 + 2*Real.pi) * K := by
  obtain ⟨hp,f,eq,d⟩ := (first_moments p sm per (simple p v 0 0 0)).mpr
    ⟨m,0,0,0,rfl⟩
  exact ⟨f,eq.symm ▸ hp,d,by rw [eq]; exact uniform sm per m a h⟩

end Inverse

end MigrationGeometry.Wave.Plane
#print axioms MigrationGeometry.Wave.Plane.Inverse.uniform
#print axioms MigrationGeometry.Wave.Plane.Inverse.controlled_inverse
