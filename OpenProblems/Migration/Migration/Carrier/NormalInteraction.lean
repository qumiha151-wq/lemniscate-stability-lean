import Migration.Carrier.AmplitudeDerivatives

/-! # The bilinear expression collecting all differentiated amplitude terms -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Modulation
namespace Vertical

def mix (a : Fields) (s : Slots) : Fields :=
  let j := a.1
  let b := a.2.1
  let c := a.2.2.1
  let d := a.2.2.2.1
  let dt₀ := a.2.2.2.2
  let v := s.1.1
  let u := s.1.2.1
  let w := s.1.2.2.1
  let i := s.2.1
  let l := s.2.2.1
  let m := s.2.2.2.1
  let n := s.2.2.2.2.1
  (j*i,j*(v+l) + b*i,
    j*(2*u+m) + b*(v+2*l) + c*i,
    j*(3*w+n) + b*(3*u+3*m) + c*(v+3*l) + d*i,
    dt₀*s.2.2.2.2.2)

def main (z : ℂ) (s : Slots) : Fields :=
  (z*s.1.1,z*s.1.2.1,z*s.1.2.2.1,z*s.1.2.2.2.1,z*s.1.2.2.2.2)

theorem mix_smul (e : ℝ) (a : Fields) (s : Slots) :
    mix (e • a) s = e • mix a s ∧ mix a (e • s) = e • mix a s := by
  simp only [mix,Prod.smul_mk,Prod.smul_fst,Prod.smul_snd,Complex.real_smul,Prod.mk.injEq]
  refine ⟨⟨?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_,?_⟩⟩ <;> ring

theorem main_smul (e : ℝ) (z : ℂ) (s : Slots) :
    main z (e • s) = e • main z s := by
  simp only [main,Prod.smul_mk,Prod.smul_fst,Prod.smul_snd,Complex.real_smul,Prod.mk.injEq]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> ring

theorem main_input (z : ℂ) (V : Jet) (x w : ℝ) :
    main z (matrix x (entries V x w)) = input V x z w := by
  rw [matrix_apply,components_eq]
  simp only [main,input,mul_assoc]

end Vertical

end Modulation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Modulation.Vertical.mix_smul
#print axioms MigrationGeometry.Carrier.Modulation.Vertical.main_smul
#print axioms MigrationGeometry.Carrier.Modulation.Vertical.main_input
