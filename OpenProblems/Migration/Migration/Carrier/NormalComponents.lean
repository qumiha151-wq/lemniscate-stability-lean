import Migration.Carrier.NormalProducts

/-! # Six real derivatives supply the finite data for a moving normal perturbation -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Modulation
namespace Vertical

abbrev RealJet := ℝ × ℝ × ℝ × ℝ × ℝ × ℝ
abbrev Slots := Fields × Fields

def entries (V : Jet) (x w : ℝ) : RealJet := (V.v x,V.u x,V.w x,V.z x,V.r x,w)

def components (x : ℝ) (q : RealJet) : Slots :=
  let v := q.1
  let a := q.2.1
  let b := q.2.2.1
  let c := q.2.2.2.1
  let d := q.2.2.2.2.1
  let w := q.2.2.2.2.2
  let i := k x
  let j := p x
  let l := -i^3/2
  let m := -(3*i^2*j)/2
  ((pair (-(i*v)) a, pair (-(j*v+i*a)) b,
    pair (-(l*v + 2*j*a + i*b)) c, pair (-(m*v + 3*l*a + 3*j*b + i*c)) d, N x*(w:ℂ)),
   (Complex.I*v,Complex.I*a,Complex.I*b,Complex.I*c,N x*(v:ℂ)))

theorem third (V : Jet) (x : ℝ) :
    deriv (b₂ V) x = -((-(3*k x^2*p x)/2)*V.v x + 3*(-k x^3/2)*V.u x +
      3*p x*V.w x + k x*V.z x) := by
  have d := (((k_d x).pow 3).neg.div_const 2).mul (V.dv x)
  have e := (p_d x).mul (V.du x)
  refine ((d.add e).add (e.add ((k_d x).mul (V.dw x)))).neg.deriv.trans ?_
  norm_num
  ring

theorem components_eq (V : Jet) (x w : ℝ) :
    components x (entries V x w) =
      ((ratio V x,one V x,two V x,three V x,N x*(w:ℂ)),
       (I₀ V x,I₁ V x,I₂ V x,I₃ V x,N x*(V.v x:ℂ))) := by
  have m : b₂ V x = -((-(k x)^3/2)*V.v x + 2*p x*V.u x + k x*V.w x) := by
    unfold b₂
    ring
  simp only [entries,components,ratio,one,two,three,m,third,I₀,I₁,I₂,I₃]

end Vertical

end Modulation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Modulation.Vertical.third
#print axioms MigrationGeometry.Carrier.Modulation.Vertical.components_eq
