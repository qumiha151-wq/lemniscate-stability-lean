import Migration.WaveEdgeSharp

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff RealInnerProductSpace
open MigrationGeometry.Wave.Plane.Inverse
namespace MigrationGeometry.Wave.Plane.Tip
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

namespace Harmonic
variable (p : Base) (a b x : ℝ)

def load : ℂ := ⟨2*a*Real.sin x*Real.cos x,b*(1-2*Real.sin x^2)⟩
def harmonic := p.δ*b*Real.sin x - (2/3)*(a+p.δ*b)*Real.sin x^3
def h1 := -p.δ*b*Real.sin x - (2/3)*(a-p.δ*b)*Real.sin x^3
def h2 := (2/3)*(p.δ*a-b)*(1-Real.cos x^3)+b*(1-Real.cos x)
def primitive := p.δ*b*(1-Real.cos x) + (2/3)*(a+p.δ*b)*(Real.cos x-1) -
    (2/9)*(a+p.δ*b)*(Real.cos x^3-1)

theorem smooth : ContDiff ℝ ∞ (load a b) := by
  have e : load a b = fun x => (2*a*Real.sin x*Real.cos x) • (1:ℂ) +
      (b*(1-2*Real.sin x^2)) • Complex.I := by
    funext t
    apply Complex.ext <;> simp only [load,Complex.add_re,Complex.add_im,Complex.smul_re,
      Complex.smul_im,Complex.one_re,Complex.one_im,Complex.I_re,Complex.I_im,smul_eq_mul,
      mul_zero,zero_add,add_zero,mul_one]
  rw [e]
  fun_prop

theorem periodic : Function.Periodic (load a b) T := by
  intro t
  simp only [load,T,Real.sin_add_two_pi,Real.cos_add_two_pi]

theorem bd : ‖load a b x‖ ≤ |a|+|b| := by
  have c := Real.abs_cos_le_one (2*x)
  rw [Real.cos_two_mul',show Real.cos x^2 - Real.sin x^2 = 1-2*Real.sin x^2 by
    linarith only [Real.sin_sq_add_cos_sq x]] at c
  have s := Real.abs_sin_le_one (2*x)
  rw [Real.sin_two_mul] at s
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  simp only [load]
  rw [show 2*a*Real.sin x*Real.cos x = a*(2*Real.sin x*Real.cos x) by ring,
    abs_mul,abs_mul b]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) s)
    (mul_le_of_le_one_right (abs_nonneg _) c)

variable {p}
theorem derivatives (e : Axes p) :
    HasDerivAt (harmonic p a b) (tangent p (load a b) x) x ∧
    HasDerivAt (h1 p a b) (mx p (load a b) x) x ∧
    HasDerivAt (h2 p a b) (my p (load a b) x) x ∧
    HasDerivAt (primitive p a b) (harmonic p a b x) x := by
  have s := Real.hasDerivAt_sin x
  have c := Real.hasDerivAt_cos x
  have w := c.const_sub 1
  have k := (c.pow 3).const_sub 1
  refine ⟨?_,?_,?_,?_⟩
  · convert (s.const_mul (p.δ*b)).sub ((s.pow 3).const_mul ((2/3)*(a+p.δ*b))) using 1 <;> try rfl
    simp only [tangent,scal,e.gr,e.gi,load]
    norm_num
    ring
  · convert (s.const_mul (-p.δ*b)).sub ((s.pow 3).const_mul ((2/3)*(a-p.δ*b))) using 1 <;> try rfl
    simp only [mx,Complex.mul_re,e.gr,e.gi,load]
    norm_num
    ring
  · convert (k.const_mul ((2/3)*(p.δ*a-b))).add (w.const_mul b) using 1 <;> try rfl
    simp only [my,Complex.mul_im,e.gr,e.gi,load]
    norm_num
    linear_combination 2*b*Real.sin x * Real.sin_sq_add_cos_sq x
  · convert ((w.const_mul (p.δ*b)).add
      ((c.sub_const 1).const_mul ((2/3)*(a+p.δ*b)))).sub
      (((c.pow 3).sub_const 1).const_mul ((2/9)*(a+p.δ*b))) using 1 <;> try rfl
    unfold harmonic
    norm_num
    linear_combination -(2/3)*(a+p.δ*b)*Real.sin x * Real.sin_sq_add_cos_sq x

end Harmonic

end MigrationGeometry.Wave.Plane.Tip
#print axioms MigrationGeometry.Wave.Plane.Tip.Harmonic.derivatives
#print axioms MigrationGeometry.Wave.Plane.Tip.Harmonic.bd
