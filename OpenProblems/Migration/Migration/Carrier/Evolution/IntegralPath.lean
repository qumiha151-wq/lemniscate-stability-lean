import Migration.Carrier.Evolution.Cumulative

/-! # Encode the time derivative by interval identities, stable under absolutely convergent series -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Evolution
variable {a b d ν M t : ℝ} {L : ℝ → ℝ → ℂ}

def Evolves (y : Paths a b) (g : Data a b) :=
  ∀ t s : Icc a b, y t - y s = cumulative t g - cumulative s g

theorem evolves_of_deriv {y z : Paths a b} {f g : ℝ → ℂ}
    (p : ∀ t : Icc a b, y t = f t) (q : ∀ t : Icc a b, z t = g t)
    (h : ∀ t, HasDerivAt f (g t) t) (c : Continuous g) : Evolves y (incl a b z) := by
  have v (t : Icc a b) : cumulative t (incl a b z) = f t - f a := by
    rw [cumulative_incl q]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => h x) (c.intervalIntegrable ..)
  intro t s
  rw [p,p,v,v,sub_sub_sub_cancel_right]

theorem Evolves.smul {y : Paths a b} {g : Data a b} (h : Evolves y g) (c : ℂ) :
    Evolves (c • y) (c • g) := by
  intro t s
  rw [ContinuousMap.smul_apply,ContinuousMap.smul_apply,map_smul,map_smul,
    ← smul_sub,← smul_sub,h t s]

theorem evolves_sum {I : Type*} {y : I → Paths a b} {g : I → Data a b}
    {z : Paths a b} {d : Data a b} (h : ∀ i, Evolves (y i) (g i))
    (s : HasSum y z) (p : HasSum g d) : Evolves z d := by
  intro t u
  have r := ((ContinuousMap.evalCLM ℂ t).hasSum s).sub ((ContinuousMap.evalCLM ℂ u).hasSum s)
  have k := ((cumulative t).hasSum p).sub ((cumulative u).hasSum p)
  exact (r.congr_fun (g := fun i => cumulative t (g i)-cumulative u (g i))
    (fun i => (h i t u).symm)).unique k

end Evolution

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Evolution.evolves_of_deriv
#print axioms MigrationGeometry.Carrier.Evolution.Evolves.smul
#print axioms MigrationGeometry.Carrier.Evolution.evolves_sum
