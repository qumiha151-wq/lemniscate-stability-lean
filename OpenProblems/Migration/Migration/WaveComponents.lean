import Migration.WaveVariation

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff RealInnerProductSpace
namespace MigrationGeometry.Wave.Plane
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

namespace Response
variable {p : Base} (f : Response p) (x : ℝ)
def P := scal (p.G x) (f.U x)
def Q := -scal (p.X x) (f.U x) - scal (p.G x) (f.W x)
def F := area (p.G x) (f.U x)
def J := -area (p.X x) (f.U x) + area (p.G x) (f.W x)
def R := -2 * f.F x - 2 * area (p.X x) (f.W x) - area (p.G x) (f.V x)

theorem dP : HasDerivAt f.P (f.Q x) x := by
  convert dscal (p.dg x) (f.dx x) using 1 <;> try rfl
  have h := f.proj x
  simp only [Q,Base.M,scal,Complex.neg_re,Complex.neg_im,Complex.sub_re,
    Complex.sub_im,Complex.smul_re,Complex.smul_im,smul_eq_mul] at h ⊢
  linarith

theorem dQ : HasDerivAt f.Q (scal (p.G x) (f.V x)) x := by
  have w := (dscal (p.dx x) (f.dx x)).neg.sub (dscal (p.dg x) (f.dw x))
  convert w using 1 <;> try rfl
  simp only [scal,Complex.add_re,Complex.add_im,Complex.neg_re,Complex.neg_im,
    Complex.sub_re,Complex.sub_im,Complex.smul_re,Complex.smul_im,smul_eq_mul]
  ring

theorem dF : HasDerivAt f.F (f.J x) x := by
  convert darea (p.dg x) (f.dx x) using 1 <;> try rfl
  simp only [J,area,Complex.neg_re,Complex.neg_im,Complex.sub_re,
    Complex.sub_im,Complex.smul_re,Complex.smul_im,smul_eq_mul]
  ring

theorem dJ : HasDerivAt f.J (f.R x) x := by
  have w := (darea (p.dx x) (f.dx x)).neg.add (darea (p.dg x) (f.dw x))
  convert w using 1 <;> try rfl
  simp only [R,F,area,Complex.add_re,Complex.add_im,Complex.neg_re,Complex.neg_im,
    Complex.sub_re,Complex.sub_im,Complex.smul_re,Complex.smul_im,smul_eq_mul]
  ring

theorem heat : deriv (deriv f.P) x = scal (p.G x) (f.V x) := by
  rw [show deriv f.P = f.Q from funext fun z => (f.dP z).deriv]
  exact (f.dQ x).deriv

def B := f.F x / p.M x
def L := f.J x - p.H x * f.B x

theorem dB : HasDerivAt f.B (f.L x / p.M x) x := by
  have h := (p.positive x).ne'
  convert (f.dF x).div (p.first x) h using 1 <;> try rfl
  unfold L B
  field_simp

theorem dL : HasDerivAt f.L (f.R x - (p.K x * f.B x + p.H x * (f.L x / p.M x))) x :=
  (f.dJ x).sub ((p.second x).mul (f.dB x))

theorem conservation :
    p.M x * (deriv f.L x + area (p.G x) (f.V x)) + 4*p.δ^2*f.B x =
      2*p.δ*f.Q x := by
  have g := lagrange (p.X x) (p.G x)
  rw [p.wr] at g
  have z := parallelogram (p.X x) (p.G x) (f.U x) (f.W x)
  rw [p.wr] at z
  have l : p.M x * f.B x = f.F x := mul_div_cancel₀ _ (p.positive x).ne'
  rw [(f.dL x).deriv,sub_add_eq_add_sub,mul_sub,mul_add (p.M x) (p.K x * f.B x),
    mul_left_comm (p.M x) (p.H x),mul_div_cancel₀ _ (p.positive x).ne']
  simp only [R,Base.K,Base.H,L,J,Q,F,Base.M] at l ⊢
  linear_combination -2*z + 4*f.B x*g +
    (2*scal (p.X x) (p.X x)+2*scal (p.G x) (p.G x))*l

end Response

end MigrationGeometry.Wave.Plane
#print axioms MigrationGeometry.Wave.Plane.Response.heat
#print axioms MigrationGeometry.Wave.Plane.Response.conservation
