import Migration.WaveEdgeJet

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff RealInnerProductSpace
open MigrationGeometry.Wave.Plane.Inverse
namespace MigrationGeometry.Wave.Plane.Tip
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

theorem parts {f : ℝ → ℂ} {w : ℂ} {x : ℝ} (a : HasDerivAt (fun t => (f t).re) w.re x)
    (b : HasDerivAt (fun t => (f t).im) w.im x) : HasDerivAt f w x := by
  have g := (a.smul_const (1:ℂ)).add (b.smul_const Complex.I)
  convert g using 1 <;> try rfl
  · funext t
    apply Complex.ext <;> simp
  · apply Complex.ext <;> simp

namespace Inputs
variable {p : Base} {v : ℝ → ℂ} (d : Inputs p v) (x : ℝ)
include d

theorem dA : HasDerivAt (A p v)
    (B p v x - (Real.cos x * (v x).re) • p.G x) x := by
  have c := Real.hasDerivAt_cos x
  have s := Real.hasDerivAt_sin x
  apply parts
  · convert c.neg.mul (d.dJ x) using 1 <;> try rfl
    simp only [B,Complex.sub_re,Complex.smul_re,smul_eq_mul,d.gr,Pi.neg_apply]
    ring
  · convert (s.neg.mul (d.dH x)).sub (c.mul (d.dZ x)) using 1 <;> try rfl
    simp only [B,Complex.sub_im,Complex.smul_im,smul_eq_mul,d.gi,Pi.neg_apply]
    ring

theorem dB : HasDerivAt (B p v)
    (-A p v x - v x + (Real.cos x * (v x).re) • p.X x) x := by
  have c := Real.hasDerivAt_cos x
  have s := Real.hasDerivAt_sin x
  apply parts
  · convert s.mul (d.dJ x) using 1 <;> try rfl
    simp only [A,Complex.add_re,Complex.neg_re,Complex.sub_re,Complex.smul_re,smul_eq_mul,d.xr]
    linear_combination (v x).re * Real.sin_sq_add_cos_sq x
  · convert (c.neg.mul (d.dH x)).add (s.mul (d.dZ x)) using 1 <;> try rfl
    simp only [A,Complex.add_im,Complex.neg_im,Complex.sub_im,Complex.smul_im,smul_eq_mul,
      d.xi,Pi.neg_apply]
    linear_combination (v x).im * Real.sin_sq_add_cos_sq x

theorem dU : HasDerivAt (U p v) (W p v x - scalar p v x • p.G x) x := by
  convert (d.dA x).add ((d.dr x).smul (p.dg x)) using 1 <;> try rfl
  unfold W scalar
  module

theorem dW : HasDerivAt (W p v) (-U p v x - v x + scalar p v x • p.X x) x := by
  convert (d.dB x).sub ((d.dr x).smul (p.dx x)) using 1 <;> try rfl
  unfold U scalar
  module

end Inputs

end MigrationGeometry.Wave.Plane.Tip
#print axioms MigrationGeometry.Wave.Plane.Tip.Inputs.dU
#print axioms MigrationGeometry.Wave.Plane.Tip.Inputs.dW
