import Migration.Carrier.ModulatedJet

/-! # Both translation and the time derivative of the oscillatory placement in physical time -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Modulation
variable {Y Z A B : ℝ → ℝ → ℂ} {ε x t τ : ℝ}

def clockFactor := 3*stress / drift

def slowTime (ε τ : ℝ) := clockFactor*ε^2*τ

def motion (ε : ℝ) (Y Z A : ℝ → ℝ → ℂ) (τ x : ℝ) :=
  placed ε (Y (slowTime ε τ)) (Z (slowTime ε τ)) (A (slowTime ε τ)) x

def timeTail (ε x : ℝ) (Zt At : ℂ) :=
  (clockFactor:ℂ) * (P x * Zt - (ε:ℂ)*Q x * At)

theorem timing {f : ℝ → ℂ} {q : ℂ} (d : HasDerivAt f q (slowTime ε τ)) :
    HasDerivAt (fun s => f (slowTime ε s)) (((clockFactor*ε^2:ℝ):ℂ)*q) τ :=
  slow_d d

theorem motion_rate (d : ε ≠ 0) (l : slowTime ε τ = t)
    {Yt Zt At : ℂ} (y : HasDerivAt (fun s => Y s (ε*x)) Yt t)
    (z : HasDerivAt (fun s => Z s (ε*x)) Zt t)
    (a : HasDerivAt (fun s => A s (ε*x)) At t) :
    HasDerivAt (fun s => motion ε Y Z A s x)
      ((ε:ℂ) * (((3*stress:ℝ):ℂ)*Yt + (ε:ℂ) * timeTail ε x Zt At)) τ := by
  subst t
  apply ((((timing y).const_mul ((drift:ℂ)/ε)).add ((timing z).const_mul (P x))).sub
    ((timing a).const_mul ((ε:ℂ)*Q x))).congr_deriv
  rw [timeTail,clockFactor,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_pow]
  field_simp [Complex.ofReal_ne_zero.mpr d,Complex.ofReal_ne_zero.mpr drift_pos.ne']
  ring

end Modulation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Modulation.motion_rate
