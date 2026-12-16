import Migration.WaveEntropy
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff RealInnerProductSpace
namespace MigrationGeometry.Wave.Plane
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

/-- Euclidean scalar product and oriented area. -/
def scal (z w : ℂ) := z.re * w.re + z.im * w.im
def area (z w : ℂ) := z.re * w.im - z.im * w.re

theorem sq (z : ℂ) : scal z z = ‖z‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq]
  rfl

theorem lagrange (x g : ℂ) :
    scal x g ^ 2 + area x g ^ 2 = scal x x * scal g g := by
  unfold scal area
  ring

theorem parallelogram (x g u w : ℂ) :
    scal g g * area x w + scal x g * (area x u - area g w) =
      scal x x * area g u + area x g * (scal x u + scal g w) := by
  unfold scal area
  ring

variable {f g : ℝ → ℂ} {x : ℝ} {b c : ℂ}

theorem re (h : HasDerivAt f b x) : HasDerivAt (fun z => (f z).re) b.re x :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h

theorem im (h : HasDerivAt f b x) : HasDerivAt (fun z => (f z).im) b.im x :=
  Complex.imCLM.hasFDerivAt.comp_hasDerivAt x h

theorem dscal (a : HasDerivAt f b x) (d : HasDerivAt g c x) :
    HasDerivAt (fun z => scal (f z) (g z)) (scal b (g x) + scal (f x) c) x := by
  have h := ((re a).mul (re d)).add ((im a).mul (im d))
  convert h using 1 <;> try rfl
  unfold scal
  ring

theorem darea (a : HasDerivAt f b x) (d : HasDerivAt g c x) :
    HasDerivAt (fun z => area (f z) (g z)) (area b (g x) + area (f x) c) x := by
  have h := ((re a).mul (im d)).sub ((im a).mul (re d))
  convert h using 1 <;> try rfl
  unfold area
  ring

/-- The spatial coordinate is chosen so that the stationary
    ellipse satisfies X'' = -X. -/
structure Base where
  X : ℝ → ℂ
  G : ℝ → ℂ
  δ : ℝ
  pos : 0 < δ
  wr : ∀ x, area (X x) (G x) = δ
  dx : ∀ x, HasDerivAt X (G x) x
  dg : ∀ x, HasDerivAt G (-(X x)) x

namespace Base
variable (p : Base) (z : ℝ)

def M := scal (p.G z) (p.G z)
def H := -2 * scal (p.X z) (p.G z)
def K := 2 * (scal (p.X z) (p.X z) - p.M z)

theorem positive : 0 < p.M z := by
  unfold M
  rw [sq]
  apply pow_pos
  apply norm_pos_iff.mpr
  intro e
  have v := p.wr z
  rw [e] at v
  exact p.pos.ne (by simpa [area] using v)

theorem first : HasDerivAt p.M (p.H z) z := by
  convert dscal (p.dg z) (p.dg z) using 1 <;> try rfl
  simp only [H,scal,Complex.neg_re,Complex.neg_im]
  ring

theorem second : HasDerivAt p.H (p.K z) z := by
  convert (dscal (p.dx z) (p.dg z)).const_mul (-2) using 1 <;> try rfl
  simp only [K,M,scal,Complex.neg_re,Complex.neg_im]
  ring

end Base

end MigrationGeometry.Wave.Plane
#print axioms MigrationGeometry.Wave.Plane.Base.first
#print axioms MigrationGeometry.Wave.Plane.Base.second
#print axioms MigrationGeometry.Wave.Plane.parallelogram
