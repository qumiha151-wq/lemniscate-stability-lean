import Migration.Carrier.Evolution.IntegralPath

/-! # Close the integral equation under approximation in the data norm -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Evolution
variable {a b d ν M t : ℝ} {L : ℝ → ℝ → ℂ}

theorem evolves_dense {u : Data a b → Paths a b} {v : Data a b → Data a b}
    (c : Continuous u) (d : Continuous v)
    (h : ∀ y, Evolves (u (incl a b y)) (v (incl a b y))) (x : Data a b) :
    Evolves (u x) (v x) := by
  intro t s
  exact dense_identity (f := fun z => u z t - u z s)
    (g := fun z => cumulative t (v z) - cumulative s (v z))
    ((c.eval_const t).sub (c.eval_const s))
    (((cumulative t).continuous.comp d).sub ((cumulative s).continuous.comp d))
    (fun y => h y t s) x

theorem extend_equation {P Q : Data a b →L[ℂ] Paths a b} {r z : ℂ}
    (h : ∀ f, Evolves (P (incl a b f)) (incl a b (r • f - z • Q (incl a b f))))
    (x : Data a b) :
    Evolves (P x) (r • x - z • incl a b (Q x)) := by
  apply evolves_dense P.continuous
    (v := fun f => r • f - z • incl a b (Q f))
    (((continuous_const (y := r)).smul continuous_id).sub
      ((continuous_const (y := z)).smul ((incl a b).continuous.comp Q.continuous))) _ x
  intro y
  simpa only [map_sub,map_smul] using h y

end Evolution

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Evolution.evolves_dense
#print axioms MigrationGeometry.Carrier.Evolution.extend_equation
