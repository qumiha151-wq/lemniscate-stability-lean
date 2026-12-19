import LengthGrowth.Smoothing.Pointwise

/-! # Homogeneity and order of polynomial curvature expressions -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff
open LengthGrowth LengthGrowth.ActualFlow
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

namespace LengthGrowth.Smoothing


abbrev Scalar := PeriodicRegularPosition → ℝ → ℝ
def fieldK (i : ℕ) : Scalar := fun g => jet g.position i
def D (f : Scalar) : Scalar := fun g => arcDerivative g.position (f g)

/-- The indices record inverse-length degree, an upper bound on the
interpolation exponent, and the highest permitted derivative order. -/
inductive Form : ℕ → ℕ → ℕ → Scalar → Prop
  | base (i : ℕ) : Form (i+1) (2*i+1) i (fieldK i)
  | relax {d w r w' r' : ℕ} {f : Scalar} (h : Form d w r f)
      (wle : w≤w') (rle : r≤r') : Form d w' r' f
  | times {d w r : ℕ} {f : Scalar} (h : Form d w r f) (a : ℝ) : Form d w r (a • f)
  | plus {d w r : ℕ} {f g : Scalar} (a : Form d w r f) (b : Form d w r g) :
      Form d w r (f+g)
  | minus {d w r : ℕ} {f g : Scalar} (a : Form d w r f) (b : Form d w r g) :
      Form d w r (f-g)
  | prod {d w r e v : ℕ} {f g : Scalar} (a : Form d w r f) (b : Form e v r g) :
      Form (d+e) (w+v) r (f*g)

namespace Form
variable {d w r : ℕ} {f : Scalar} (hf : Form d w r f)
include hf

theorem smooth (g : PeriodicRegularPosition) : ContDiff ℝ ∞ (f g) := by
  induction hf with
  | base i => exact jet_s g i
  | relax _ _ _ ih => exact ih
  | times _ a ih => exact contDiff_const.mul ih
  | plus _ _ ih jh => exact ih.add jh
  | minus _ _ ih jh => exact ih.sub jh
  | prod _ _ ih jh => exact ih.mul jh

theorem periodic (g : PeriodicRegularPosition) : Function.Periodic (f g) g.period := by
  induction hf with
  | base i => exact jet_p g i
  | relax _ _ _ ih => exact ih
  | times _ a ih => exact fun x => congrArg (fun z : ℝ => a*z) (ih x)
  | plus _ _ ih jh => exact fun x => congrArg₂ (·+·) (ih x) (jh x)
  | minus _ _ ih jh => exact fun x => congrArg₂ (·-·) (ih x) (jh x)
  | prod _ _ ih jh => exact fun x => congrArg₂ (·*·) (ih x) (jh x)

theorem der (g : PeriodicRegularPosition) (x : ℝ) :
    HasDerivAt (f g) (deriv (f g) x) x :=
  ((hf.smooth g).differentiable (by simp) x).hasDerivAt

theorem differentiate : Form (d+1) (w+2) (r+1) (D f) := by
  induction hf with
  | base i =>
    rw [show 2*i+1+2=2*(i+1)+1 by omega]
    exact base (i+1)
  | relax _ h k ih => exact ih.relax (by omega) (by omega)
  | @times d w r f h a ih =>
    suffices D (a • f)=a • D f by rw [this];exact ih.times a
    funext g x
    change (speed g.position x)⁻¹*deriv (fun u => a*f g u) x=
      a*((speed g.position x)⁻¹*deriv (f g) x)
    rw [((h.der g x).const_mul a).deriv]
    ring
  | @plus d w r f h a b ih jh =>
    suffices D (f+h)=D f+D h by rw [this];exact ih.plus jh
    funext g x
    change (speed g.position x)⁻¹*deriv (f g+h g) x=
      (speed g.position x)⁻¹*deriv (f g) x+(speed g.position x)⁻¹*deriv (h g) x
    rw [((a.der g x).add (b.der g x)).deriv,mul_add]
  | @minus d w r f h a b ih jh =>
    suffices D (f-h)=D f-D h by rw [this];exact ih.minus jh
    funext g x
    change (speed g.position x)⁻¹*deriv (f g-h g) x=
      (speed g.position x)⁻¹*deriv (f g) x-(speed g.position x)⁻¹*deriv (h g) x
    rw [((a.der g x).sub (b.der g x)).deriv,mul_sub]
  | @prod d w r e v f h a b ih jh =>
    have y : D (f*h)=D f*h+f*D h := by
      funext g x
      change (speed g.position x)⁻¹*deriv (f g*h g) x=
        (speed g.position x)⁻¹*deriv (f g) x*h g x+f g x*((speed g.position x)⁻¹*deriv (h g) x)
      rw [((a.der g x).mul (b.der g x)).deriv]
      ring
    rw [y]
    apply plus
    · rw [show d+e+1=d+1+e by omega,show w+v+2=w+2+v by omega]
      exact ih.prod (b.relax le_rfl (by omega))
    · exact (a.relax le_rfl (by omega)).prod jh

end Form

end LengthGrowth.Smoothing

#print axioms LengthGrowth.Smoothing.Form.differentiate
