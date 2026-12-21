import Migration.Carrier.SlowLinearization

/-! # The corresponding vector perturbation is an explicit differential lift to the long period -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Modulation
variable {Y U : ℝ → ℝ → ℂ} {e s t a x τ : ℝ}

def liftU (U : ℝ → ℂ) (x : ℝ) :=
  U x + P x / drift * deriv U x - Q x / drift * deriv (deriv U) x

def stretch (U : ℝ → ℂ) (e x : ℝ) := U (e*x)

theorem stretch_one {f : ℝ → ℂ} (d : ContDiff ℝ ∞ f) (e : ℝ) :
    deriv (stretch f e) = fun x => (e:ℂ)*deriv f (e*x) :=
  funext fun x => (slow d e x).deriv

theorem stretch_two {f : ℝ → ℂ} (d : ContDiff ℝ ∞ f) (e x : ℝ) :
    deriv (deriv (stretch f e)) x = (e:ℂ)*((e:ℂ)*deriv (deriv f) (e*x)) := by
  rw [stretch_one d]
  exact ((slow (smooth_deriv d) e x).const_mul (e:ℂ)).deriv

theorem variation_track (d : ContDiff ℝ ∞ (Y (slowTime e τ)))
    (f : ContDiff ℝ ∞ (U (slowTime e τ))) (b : e ≠ 0) (x : ℝ) :
    (fun s => track (vary Y U e s) e τ x) =
      path (track Y e τ x) (liftU (stretch (U (slowTime e τ)) e) x) := by
  funext s
  unfold track motion
  rw [vary_aa d f,vary_a d f,liftU,stretch_two f,stretch_one f]
  simp only [placed,vary,path,da,stretch,Complex.ofReal_div]
  have l := Complex.ofReal_ne_zero.mpr b
  have m := Complex.ofReal_ne_zero.mpr drift_pos.ne'
  field_simp
  ring

theorem lifted_d (d : ContDiff ℝ ∞ (Y (slowTime e τ)))
    (f : ContDiff ℝ ∞ (U (slowTime e τ))) (b : e ≠ 0) (x : ℝ) :
    HasDerivAt (fun s => track (vary Y U e s) e τ x)
      (liftU (stretch (U (slowTime e τ)) e) x) 0 := by
  rw [variation_track d f b x]
  exact path_d _ _ _

end Modulation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Modulation.stretch_two
#print axioms MigrationGeometry.Carrier.Modulation.variation_track
#print axioms MigrationGeometry.Carrier.Modulation.lifted_d
