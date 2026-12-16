import Migration.WaveHarmonic

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff RealInnerProductSpace
open MigrationGeometry.Wave.Plane.Inverse
namespace MigrationGeometry.Wave.Plane.Tip
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

namespace Harmonic

variable {p : Base} (e : Axes p) (a b : ℝ)
include e

theorem data : Load p (load a b) (|a|+|b|) := by
  have c := p.smooth.continuous.mul (smooth a b).continuous
  refine ⟨⟨e,smooth a b,periodic a b,?_,?_,?_⟩,bd a b⟩
  · apply test (smooth_tangent p (smooth a b)).continuous
      (fun x => (derivatives a b x e).1)
    intro x
    simp only [harmonic,T,Real.sin_add_two_pi]
  · have c1 : Continuous (mx p (load a b)) := Complex.continuous_re.comp c
    apply test c1 (fun x => (derivatives a b x e).2.1)
    intro x
    simp only [h1,T,Real.sin_add_two_pi]
  · have c2 : Continuous (my p (load a b)) := Complex.continuous_im.comp c
    apply test c2 (fun x => (derivatives a b x e).2.2.1)
    intro x
    simp only [h2,T,Real.cos_add_two_pi]

theorem evaluate :
    height p (load a b) = (-8*a+10*p.δ*b)/9 ∧
    tilt p (load a b) = ((12*p.δ^2-8)*a+16*p.δ*b)/9 := by
  have c2 : Continuous (my p (load a b)) :=
    Complex.continuous_im.comp (p.smooth.continuous.mul (smooth a b).continuous)
  have hp : Function.Periodic (primitive p a b) T := by
    intro t
    simp only [primitive,T,Real.cos_add_two_pi]
  have qeq : harmonic p a b = q p (load a b) := center
    (smooth_tangent p (smooth a b)).continuous
    (fun x => (derivatives a b x e).1) (fun x => (derivatives a b x e).2.2.2) hp
  have j := integrate c2 (fun x => (derivatives a b x e).2.2.1) Real.pi
  have h := integrate (show Continuous (harmonic p a b) by
    rw [qeq]; exact (smooth_q p (smooth a b)).continuous)
    (fun x => (derivatives a b x e).2.2.2) Real.pi
  rw [qeq] at h
  simp only [h2,primitive,Real.cos_zero,Real.cos_pi] at h j
  unfold tilt height
  constructor
  · linarith only [h]
  · linarith only [h,congrArg (p.δ * ·) j]

theorem vertical :
    derivative p (load 0 1) = 8/(9*p.δ) ∧ position p (load 0 1) = 5/9 := by
  have d := p.pos
  obtain ⟨u,w⟩ := evaluate e 0 1
  rw [derivative,position,w,u]
  simp only [mul_zero,mul_one,zero_add]
  rw [abs_of_pos (by positivity : 0 < 16*p.δ/9),abs_of_pos (by positivity : 0 < 10*p.δ/9)]
  constructor <;> field_simp <;> ring

theorem horizontal :
    derivative p (load 1 0) = |12*p.δ^2-8|/(18*p.δ^2) ∧
    position p (load 1 0) = 4/(9*p.δ) := by
  have d := p.pos
  obtain ⟨u,w⟩ := evaluate e 1 0
  rw [derivative,position,w,u]
  simp only [mul_zero,mul_one,add_zero]
  rw [abs_div,abs_div,abs_neg]
  norm_num
  constructor <;> field_simp <;> ring
end Harmonic

end MigrationGeometry.Wave.Plane.Tip
#print axioms MigrationGeometry.Wave.Plane.Tip.Harmonic.data
#print axioms MigrationGeometry.Wave.Plane.Tip.Harmonic.evaluate
#print axioms MigrationGeometry.Wave.Plane.Tip.Harmonic.vertical
#print axioms MigrationGeometry.Wave.Plane.Tip.Harmonic.horizontal
