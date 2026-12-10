import Migration.MaterialAngleLift

noncomputable section
open Set
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel.ExactInitial

abbrev Mode := ℕ × ℤ × ℤ

def series (modes:List Mode) (x:ℝ) : ℝ :=
  (modes.map fun m=>(m.2.1:ℝ)*Real.cos (m.1*x)+(m.2.2:ℝ)*Real.sin (m.1*x)).sum

def slope (modes:List Mode) : ℤ := (modes.map fun m=>(m.1:ℤ)*m.2.2).sum

private theorem series_cons (m:Mode) (ms:List Mode) :
    series (m::ms)=fun x=>(m.2.1:ℝ)*Real.cos (m.1*x)+(m.2.2:ℝ)*Real.sin (m.1*x)+series ms x:=by
  funext x
  simp [series]

theorem series_smooth (modes:List Mode) : ContDiff ℝ ∞ (series modes) := by
  induction modes with
  | nil => exact contDiff_const
  | cons m ms ih =>
    rw [series_cons]
    exact (by fun_prop : ContDiff ℝ ∞ (fun x:ℝ=>(m.2.1:ℝ)*Real.cos (m.1*x)+(m.2.2:ℝ)*Real.sin (m.1*x))).add ih

theorem series_periodic (modes:List Mode) : Function.Periodic (series modes) (2*Real.pi) := by
  induction modes with
  | nil => intro _;rfl
  | cons m ms ih =>
    intro x
    simp only [series_cons,mul_add,Real.cos_add_nat_mul_two_pi,Real.sin_add_nat_mul_two_pi,ih x]

theorem series_hasDerivAt_zero (modes:List Mode) : HasDerivAt (series modes) (slope modes:ℝ) 0 := by
  induction modes with
  | nil =>
    rw [show series []=(fun _ : ℝ=>0) from rfl,show (slope []:ℝ)=0 by simp [slope]]
    exact hasDerivAt_const 0 0
  | cons m ms ih =>
    have lin:= (hasDerivAt_id (0:ℝ)).const_mul (m.1:ℝ)
    have tr:=((lin.cos.const_mul (m.2.1:ℝ)).add (lin.sin.const_mul (m.2.2:ℝ))).add ih
    rw [series_cons]
    simpa [slope,Pi.add_def,mul_comm] using tr

/-- The exact two dyadic corrections and the constant from the initial curve data. -/
def raw (modes:List Mode) (x:ℝ) : ℝ :=
  (110290786044583+series modes x)/70368744177664+
  (113680087014457274194441/40564819207303340847894502572032)*Real.sin x+
  (69782410448738776397108433/10384593717069655257060992658440192)*Real.cos (24*x)

theorem raw_smooth (modes:List Mode) : ContDiff ℝ ∞ (raw modes) := by
  have sm:=series_smooth modes
  unfold raw
  fun_prop

theorem raw_periodic (modes:List Mode) : Function.Periodic (raw modes) (2*Real.pi) := by
  intro x
  simp only [raw,series_periodic modes x,Real.sin_periodic x,mul_add]
  rw [show (24:ℝ)*(2*Real.pi)=((24:ℕ):ℝ)*(2*Real.pi) by norm_num,Real.cos_add_nat_mul_two_pi]

/-- The correction to the first sine coefficient prevents cancellation of the
initial derivative for every possible table of integer base coefficients. -/
theorem raw_deriv_ne_zero (modes:List Mode) : deriv (raw modes) 0≠0 := by
  have lin:HasDerivAt (fun x:ℝ=>24*x) 24 0:=by simpa using (hasDerivAt_id (0:ℝ)).const_mul 24
  have d:=((((series_hasDerivAt_zero modes).const_add 110290786044583).div_const 70368744177664).add
    ((Real.hasDerivAt_sin 0).const_mul (113680087014457274194441/40564819207303340847894502572032))).add
    (lin.cos.const_mul (69782410448738776397108433/10384593717069655257060992658440192))
  change deriv (raw modes) 0≠0
  rw [show deriv (raw modes) 0=_ from d.deriv]
  norm_num
  intro h
  have bad : ((slope modes:ℤ):ℝ)*576460752303423488= -113680087014457274194441 := by linarith
  have impossible : slope modes*576460752303423488= -113680087014457274194441 := by exact_mod_cast bad
  omega

end MigrationGeometry.RestartDuhamel.ExactInitial
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.raw_deriv_ne_zero
