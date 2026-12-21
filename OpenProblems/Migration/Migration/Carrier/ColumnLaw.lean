import Migration.Carrier.OperatorEstimate

/-! # Vary the tangent multiplier alone before expanding the geometric law -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Modulation
namespace Scale
variable {D : Scale} {x e : ℝ}

def shift (D : Scale) (q : ℂ) : Scale := { D with z := D.z+q }

def column (h : ℂ) : Fields := (h,0,0,0,0)

theorem shift_value (D : Scale) (e : ℝ) (q : ℂ) :
    (D.shift q).value e = D.value e + q := by
  simp only [shift,value,add_right_comm]

theorem shift_fields (D : Scale) (e : ℝ) (q : ℂ) :
    (D.shift q).asFields e = D.asFields e + column q := by
  simp only [asFields,shift_value,column,Prod.mk_add_mk,add_zero]
  rfl

theorem asFields_eq (u : D.z ≠ 0) (v : D.value e ≠ 0) (x : ℝ) :
    law x (D.asFields e) = e * transverse x D.balance + e^2 * D.remainder e x := by
  simp only [law,asFields,D.quotient_scale e,D.first_scale e,D.second_scale e]
  exact D.exact_split e x u v

theorem shifted_eq (u : D.z ≠ 0) (v : D.value e ≠ 0) (x : ℝ) (h : ℂ) :
    (fun s : ℝ => law x (D.asFields e + s • column h)) =ᶠ[𝓝 0]
      fun s => e * transverse x (D.shift ((s:ℂ)*h)).balance +
        e^2 * (D.shift ((s:ℂ)*h)).remainder e x := by
  have w (z : ℂ) (p : z ≠ 0) : ∀ᶠ (s : ℝ) in 𝓝 (0:ℝ), z+(s:ℂ)*h ≠ 0 :=
    (path_d z h 0).continuousAt.eventually_ne (by rwa [path_zero])
  filter_upwards [w _ u,w _ v] with s a b
  have j : s • column h = column ((s:ℂ)*h) := by simp [column,Complex.real_smul]
  rw [j,← shift_fields,asFields_eq a (by rwa [shift_value])]

end Scale

end Modulation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Modulation.Scale.shift_fields
#print axioms MigrationGeometry.Carrier.Modulation.Scale.asFields_eq
#print axioms MigrationGeometry.Carrier.Modulation.Scale.shifted_eq
