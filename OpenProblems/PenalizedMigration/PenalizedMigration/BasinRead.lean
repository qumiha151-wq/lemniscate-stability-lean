import PenalizedMigration.BasinSlice

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.RestartDuhamel.Charge.Basin
open PhysicalModes AngularReality AngleRecovery Parametric GeometricRate
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

/-! Endpoint readout defined on the *whole* state space. There is no need
to extend a neighbourhood of admissible closed initial data. -/

def arm (r : ℝ) (a : ℝ → ℝ → ℝ) (m : ℝ → ℝ) (t x : ℝ) : ℂ :=
  ∫ y in (0:ℝ)..x, (scaleR r a m t:ℂ)*direction (a t y)

def impulse (r : ℝ) (a : ℝ → ℝ → ℝ) (m : ℝ → ℝ) (t : ℝ) : ℂ :=
  ∫ u in (0:ℝ)..t, (scaleR r a m u:ℂ)*(∫ x in (0:ℝ)..period, bulk (a u) (m u) x)

def display (b : ℂ) (r : ℝ) (a : ℝ → ℝ → ℝ) (m : ℝ → ℝ) (t x : ℝ) : ℂ :=
  b + ((∫ y in (0:ℝ)..period, arm r a m 0 y) + impulse r a m t -
    (∫ y in (0:ℝ)..period, arm r a m t y)) / (period:ℂ) + arm r a m t x

variable {h : ℝ}

def screen (hh : 0<h) (b : ℂ) (r : ℝ) (z : State h) :=
  display b r (nativePhase hh z.1) (amount hh z)

variable {X : Type} [TopologicalSpace X]
  {b : X → ℂ} {r : X → ℝ} {z : X → State h} {t s : X → ℝ}

theorem read_scale (hh : 0<h) (cr : Continuous r) (cz : Continuous z) (ct : Continuous t) :
    Continuous (fun x => scaleR (r x) (nativePhase hh (z x).1) (amount hh (z x)) (t x)) := by
  have a := native_slice hh (cz.fst.comp (show Continuous (Prod.fst : X × ℝ → X) from continuous_fst)) continuous_snd
  have p := a.mean (act_cont hh (cz.comp continuous_fst) continuous_snd)
  exact cr.mul (Real.continuous_exp.comp
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (μ:=volume) (f:=fun x u => drift (nativePhase hh (z x).1 u) (amount hh (z x) u))
      (a₀:=0) p ct).neg)

theorem read_arm (hh : 0<h) (cr : Continuous r) (cz : Continuous z)
    (ct : Continuous t) (cs : Continuous s) :
    Continuous (fun x => arm (r x) (nativePhase hh (z x).1) (amount hh (z x)) (t x) (s x)) := by
  have a := native_slice hh cz.fst ct
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (μ:=volume) (f:=fun x y =>
      (scaleR (r x) (nativePhase hh (z x).1) (amount hh (z x)) (t x):ℂ)*
        direction (nativePhase hh (z x).1 (t x) y)) (a₀:=0)
      (((Complex.continuous_ofReal.comp (read_scale hh cr cz ct)).comp continuous_fst).mul
        a.frame) cs

theorem mean_arm (hh : 0<h) (cr : Continuous r) (cz : Continuous z) (ct : Continuous t) :
    Continuous (fun x => ∫ y in (0:ℝ)..period,
      arm (r x) (nativePhase hh (z x).1) (amount hh (z x)) (t x) y) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ:=volume) (f:=fun x =>
      arm (r x) (nativePhase hh (z x).1) (amount hh (z x)) (t x))
    (read_arm hh (cr.comp continuous_fst) (cz.comp continuous_fst)
      (ct.comp continuous_fst) continuous_snd) 0 period

theorem read_impulse (hh : 0<h) (cr : Continuous r) (cz : Continuous z) (ct : Continuous t) :
    Continuous (fun x => impulse (r x) (nativePhase hh (z x).1) (amount hh (z x)) (t x)) := by
  have a := native_slice hh (cz.fst.comp (show Continuous (Prod.fst : X × ℝ → X) from continuous_fst)) continuous_snd
  have f := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ:=volume) (a.recoil (act_cont hh (cz.comp continuous_fst) continuous_snd)) 0 period
  have d := read_scale hh (cr.comp continuous_fst) (cz.comp continuous_fst) continuous_snd
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (μ:=volume) (f:=fun x u =>
      (scaleR (r x) (nativePhase hh (z x).1) (amount hh (z x)) u:ℂ)*
        (∫ y in (0:ℝ)..period, bulk (nativePhase hh (z x).1 u) (amount hh (z x) u) y))
    (a₀:=0) ((Complex.continuous_ofReal.comp d).mul f) ct

theorem screen_cont (hh : 0<h) (cb : Continuous b) (cr : Continuous r) (cz : Continuous z)
    (ct : Continuous t) (cs : Continuous s) :
    Continuous (fun x => screen hh (b x) (r x) (z x) (t x) (s x)) :=
  (cb.add ((((mean_arm hh cr cz (continuous_const (y:=(0:ℝ)))).add
    (read_impulse hh cr cz ct)).sub (mean_arm hh cr cz ct)).div_const (period:ℂ))).add
      (read_arm hh cr cz ct cs)

end MigrationGeometry.RestartDuhamel.Charge.Basin
#print axioms MigrationGeometry.RestartDuhamel.Charge.Basin.read_scale
#print axioms MigrationGeometry.RestartDuhamel.Charge.Basin.read_arm
#print axioms MigrationGeometry.RestartDuhamel.Charge.Basin.read_impulse
#print axioms MigrationGeometry.RestartDuhamel.Charge.Basin.screen_cont
