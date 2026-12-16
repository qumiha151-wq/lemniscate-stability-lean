import PenalizedMigration.ChargeWeight

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.RestartDuhamel.Charge
open PhysicalModes AngularReality AngleRecovery
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

abbrev State (h : ℝ) := Spectrum h × Spectrum h
abbrev Launch := Data × Data
variable {h : ℝ}

def atTime (t : Icc (0:ℝ) h) : State h →L[ℝ] Launch :=
  (dataAtL t).prodMap (dataAtL t)

def scale (a : ℝ) : State h →L[ℝ] State h :=
  (twist a).prodMap (twist a)

def integrate (hh : 0<h) : State h →L[ℝ] State h :=
  (liftLinear hh).prodMap (liftLinear hh)

theorem scale_cancel (a : ℝ) (x : State h) : scale (-a) (scale a x) = x :=
  Prod.ext (twist_cancel a x.1) (twist_cancel a x.2)

theorem cancel_scale (a : ℝ) (x : State h) : scale a (scale (-a) x) = x := by
  simpa only [neg_neg] using scale_cancel (-a) x

theorem scale_at (a : ℝ) (x : State h) (t : Icc (0:ℝ) h) :
    atTime t (scale a x) = Real.exp (a*(t:ℝ)) • atTime t x := by
  apply Prod.ext
  · apply Subtype.ext; funext n
    rfl
  · apply Subtype.ext; funext n
    rfl

theorem atTime_ext {x y : State h} (he : ∀ t, atTime t x = atTime t y) : x = y := by
  apply Prod.ext
  · apply Subtype.ext; funext n; apply ContinuousMap.ext; intro t
    exact congrArg (fun z : Launch => z.1 n) (he t)
  · apply Subtype.ext; funext n; apply ContinuousMap.ext; intro t
    exact congrArg (fun z : Launch => z.2 n) (he t)

def Instant (F : State h → State h) : Prop :=
  ∀ t x y, atTime t x = atTime t y → atTime t (F x) = atTime t (F y)

private theorem line_deriv (x v : State h) :
    HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
  simpa only [one_smul,id_eq] using (((hasDerivAt_id (0:ℝ)).smul_const v).const_add x)

/-- Any instantaneous nonlinearity has a linearization that commutes with
multiplication by a scalar function of time. This avoids expanding its Jacobian. -/
theorem Instant.linear {F : State h → State h} (loc : Instant F) (x v : State h)
    (d : DifferentiableAt ℝ F x) (a : ℝ) :
    fderiv ℝ F x (scale a v) = scale a (fderiv ℝ F x v) := by
  apply atTime_ext
  intro t
  let c := Real.exp (a*(t:ℝ))
  have rate (w : State h) :
      HasDerivAt (fun s : ℝ => atTime t (F (x+s • w))) (atTime t (fderiv ℝ F x w)) 0 := by
    have dx : HasFDerivAt F (fderiv ℝ F x) (x+(0:ℝ) • w) := by
      simpa using d.hasFDerivAt
    exact (atTime t).hasFDerivAt.comp_hasDerivAt _ (dx.comp_hasDerivAt _ (line_deriv x w))
  have eq : (fun s : ℝ => atTime t (F (x+s • scale a v))) =
      (fun s : ℝ => atTime t (F (x+s • c • v))) := by
    funext s
    apply loc
    rw [map_add,map_add,map_smul,map_smul,map_smul,scale_at]
  have rv := rate (scale a v)
  rw [eq] at rv
  simpa only [map_smul,scale_at,c] using rv.unique (rate (c • v))

theorem integrate_gain (hh : 0<h) {c : ℝ} (hc : 1 ≤ c) (x : State h) :
    ‖scale (-(c^2)) (integrate hh (scale (c^2) x))‖ ≤ (2/c)*‖x‖ := by
  have hp : 0 < c := zero_lt_one.trans_le hc
  rw [Prod.norm_def,Prod.norm_def,mul_max_of_nonneg _ _ (by positivity)]
  exact max_le_max (damped_gain hh hc x.1) (damped_gain hh hc x.2)

end MigrationGeometry.RestartDuhamel.Charge
#print axioms MigrationGeometry.RestartDuhamel.Charge.Instant.linear
#print axioms MigrationGeometry.RestartDuhamel.Charge.integrate_gain
