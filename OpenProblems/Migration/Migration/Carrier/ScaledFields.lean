import Migration.Carrier.JacobianDifference

/-! # A smooth difference of the full linearized coefficient maps, with no discarded terms -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Modulation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {e x : E → ℝ} {K : Set E}
variable {D : E → Scale}

namespace Scale

def asFields (D : Scale) (e : ℝ) : Fields :=
  (D.value e,(e:ℂ)*D.slope e,(e:ℂ)^2*D.b,(e:ℂ)^2*D.c,D.velocity e)

def increment (D : Scale) (e : ℝ) : Fields :=
  ((e:ℂ)*D.f,D.slope e,(e:ℂ)*D.b,(e:ℂ)*D.c,D.V+(e:ℂ)*D.W)

theorem split_fields (R : Scale) (s : ℝ) :
    R.asFields s = frozen R.z + s • R.increment s := by
  simp [asFields,frozen,increment,velocity,value,Complex.real_smul,sq,mul_assoc,mul_add]

theorem expansion (h : ∀ p ∈ K, Smooth D p) (l : ∀ p ∈ K, ContDiffAt ℝ ∞ e p) :
    Expands e K (fun p => (D p).asFields (e p)) (fun p => frozen (D p).z) := by
  simp only [split_fields]
  apply Expands.step l
  · exact fun p hp => (h p hp).z.prodMk contDiffAt_const
  intro p hp
  have a := h p hp
  have s := castC (l p hp)
  exact (s.mul a.f).prodMk ((a.slope (l p hp)).prodMk
    ((s.mul a.b).prodMk ((s.mul a.c).prodMk (a.V.add (s.mul a.W)))))

theorem expansion_jac (h : ∀ p ∈ K, Smooth D p) (l : ∀ p ∈ K, ContDiffAt ℝ ∞ e p)
    (d : ∀ p ∈ K, ContDiffAt ℝ ∞ x p)
    (u : ∀ p ∈ K, (D p).value (e p) ≠ 0) (v : ∀ p ∈ K, (D p).z ≠ 0) :
    Expands e K (fun p => jac (x p) ((D p).asFields (e p))) (fun p => jac (x p) (frozen (D p).z)) :=
  (expansion h l).jac d u v

end Scale

end Modulation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Modulation.Scale.split_fields
#print axioms MigrationGeometry.Carrier.Modulation.Scale.expansion
#print axioms MigrationGeometry.Carrier.Modulation.Scale.expansion_jac
