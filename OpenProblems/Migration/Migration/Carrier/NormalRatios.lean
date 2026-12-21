import Migration.Carrier.FrozenLaw
import Migration.Carrier.NormalJet

/-! # Differentiate a frozen normal displacement in the moving tangent frame -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Modulation
namespace Vertical
variable (V : Jet) (x : ℝ)

def pair (a b : ℝ) := (a:ℂ) + Complex.I*(b:ℂ)

def b₂ := -((-(k x)^3/2)*V.v x + p x*V.u x + (p x*V.u x + k x*V.w x))

def ratio := pair (-(k x * V.v x)) (V.u x)
def one := pair (-(p x * V.v x + k x * V.u x)) (V.w x)
def two := pair (b₂ V x) (V.z x)
def three := pair (deriv (b₂ V) x) (V.r x)

theorem pair_d {a b : ℝ → ℝ} {u v : ℝ} (d : HasDerivAt a u x) (h : HasDerivAt b v x) :
    HasDerivAt (fun s => pair (a s) (b s)) (pair u v) x :=
  d.ofReal_comp.add (h.ofReal_comp.const_mul _)

theorem ratio_d : HasDerivAt (ratio V) (one V x) x :=
  pair_d x ((k_d x).mul (V.dv x)).neg (V.du x)

theorem one_d : HasDerivAt (one V) (two V x) x :=
  pair_d x (((p_d x).mul (V.dv x)).add ((k_d x).mul (V.du x))).neg (V.dw x)

theorem two_d : HasDerivAt (two V) (three V x) x := by
  have d := (((k_d x).pow 3).neg.div_const 2).mul (V.dv x)
  have e := (p_d x).mul (V.du x)
  have m : DifferentiableAt ℝ (b₂ V) x :=
    ((d.add e).add (e.add ((k_d x).mul (V.dw x)))).neg.differentiableAt
  exact pair_d x m.hasDerivAt (V.dz x)

theorem rep (z : ℂ) : frame (fun s => z * N s * (V.v s:ℂ)) x = z*ratio V x := by
  have g := ((N_d x).const_mul z).mul (V.dv x).ofReal_comp
  simp only [Pi.mul_def] at g
  rw [frame,g.deriv,N,ratio,pair,Complex.ofReal_neg,Complex.ofReal_mul]
  have l : T x * conj (T x) = 1 := by rw [Complex.mul_conj',T_norm]; simp
  linear_combination z * (-(k x:ℂ) * V.v x + Complex.I*V.u x) * l

end Vertical

end Modulation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Modulation.Vertical.ratio_d
#print axioms MigrationGeometry.Carrier.Modulation.Vertical.one_d
#print axioms MigrationGeometry.Carrier.Modulation.Vertical.two_d
#print axioms MigrationGeometry.Carrier.Modulation.Vertical.rep
