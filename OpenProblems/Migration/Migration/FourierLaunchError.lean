import Migration.FourierLaunchModes

noncomputable section
namespace MigrationGeometry.NormalJacobi.Rounding.Input.Launch
open MigrationGeometry.RestartDuhamel.ExactInitial

def denom : ℕ := 2^113
def corrections : List JetMode := [
  (0,110290786044583*(2:ℤ)^67,0),
  (1,0,113680087014457274194441*(2:ℤ)^8),
  (24,69782410448738776397108433,0)]
def original := join (scaled (2^67) referenceModes) corrections

theorem original_value (x : ℝ) : series original x=(denom:ℝ)*initialAngle x := by
  rw [original,join_value,scaled_value]
  change _=(denom:ℝ)*raw referenceModes x
  simp only [corrections,series_cons',modeValue]
  rw [show series [] x=0 from rfl]
  norm_num [raw,denom]
  ring

theorem error_value (bins : List (List Raw)) (r : List JetMode)
    (eqn : r=join original (scaled (-(2^56)) (collect 1 bins))) (x : ℝ) :
    series r x=(denom:ℝ)*(initialAngle x-spatialField bins.flatten (2^57) 0 Real.pi 1 x) := by
  rw [eqn,join_value,scaled_value,original_value,collect_value]
  simp only [spatialField,one_mul,one_pow,Nat.cast_pow,Nat.cast_ofNat,Int.cast_one,
    Int.cast_neg,Int.cast_pow,Int.cast_ofNat]
  unfold denom
  push_cast
  ring

theorem slope_error (bins : List (List Raw)) (r : List JetMode)
    (value : ∀x, series r x=(denom:ℝ)*(initialAngle x-spatialField bins.flatten (2^57) 0 Real.pi 1 x))
    (x : ℝ) :
    series (r.map diffMode) x=(denom:ℝ)*(rawSlope x-spatialField bins.flatten (2^57) 1 Real.pi 1 x) := by
  have der:=((angle_deriv x).sub (spatialField_deriv bins.flatten (2^57) 0 Real.pi 1 x)).const_mul (denom:ℝ)
  exact (series_derivative r x).unique ((funext value) ▸ der)

theorem second_error (bins : List (List Raw)) (r : List JetMode)
    (value : ∀x, series (r.map diffMode) x=(denom:ℝ)*(rawSlope x-spatialField bins.flatten (2^57) 1 Real.pi 1 x))
    (x : ℝ) : series ((r.map diffMode).map diffMode) x=
      (denom:ℝ)*(rawSecond x-spatialField bins.flatten (2^57) 2 Real.pi 1 x) := by
  have der:=((slope_deriv x).sub (spatialField_deriv bins.flatten (2^57) 1 Real.pi 1 x)).const_mul (denom:ℝ)
  exact (series_derivative (r.map diffMode) x).unique ((funext value) ▸ der)

theorem error_bound (r : List JetMode) (x e q : ℝ) (mass : totalAmplitude r≤(q*(denom:ℝ)))
    (h : series r x=(denom:ℝ)*e) : |e|≤q := by
  have small := (series_bound r x).trans mass
  rw [h,abs_mul,abs_of_pos (by norm_num [denom] : (0:ℝ)<denom)] at small
  nlinarith only [small,show (0:ℝ)<denom by norm_num [denom]]

end MigrationGeometry.NormalJacobi.Rounding.Input.Launch
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.second_error
