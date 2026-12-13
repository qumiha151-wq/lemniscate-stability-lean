import Migration.LabelCurvature

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
open Flow GeometricRate PhysicalModes Evolution
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

def rawCurve (f : ℝ → ℝ → ℝ) (ρ : ℝ → ℝ) (b : ℝ → ℂ) (s x : ℝ) : ℂ :=
  b s + (ρ s:ℂ) * ((∫ u in (0:ℝ)..x, direction (f s u)) - (x:ℂ) * centreDir f s)

variable {f : ℝ → ℝ → ℝ} {ρ : ℝ → ℝ} {b : ℝ → ℂ}

theorem raw_properties (sf : ContDiff ℝ ∞ (Function.uncurry f))
    (sr : ContDiff ℝ ∞ ρ) (sb : ContDiff ℝ ∞ b) (pf : ∀ s, Function.Periodic (f s) period) :
    ContDiff ℝ ∞ (centreDir f) ∧ ContDiff ℝ ∞ (Function.uncurry (rawCurve f ρ b)) ∧
    (∀ s, rawCurve f ρ b s 0 = b s) ∧ (∀ s, Function.Periodic (rawCurve f ρ b s) period) ∧
    ∀ s x, HasDerivAt (rawCurve f ρ b s) ((ρ s:ℂ)*(direction (f s x)-centreDir f s)) x := by
  obtain ⟨sc,Y,sy,base,per,vel⟩ := projected_primitive sf sr sb pf
  have eq : Y = rawCurve f ρ b := by
    funext s x
    have cs : Continuous (f s) := sf.continuous.comp (continuous_const.prodMk continuous_id)
    have cd : Continuous (fun u => direction (f s u)) :=
      ((Complex.continuous_ofReal.comp cs).mul continuous_const).cexp
    have ci : Continuous (fun u => (ρ s:ℂ)*(direction (f s u)-centreDir f s)) :=
      continuous_const.mul (cd.sub continuous_const)
    have id := intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=Y s) (a:=0) (b:=x)
      (fun u _ => vel s u) (ci.intervalIntegrable ..)
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
      (cd.intervalIntegrable ..) intervalIntegrable_const,intervalIntegral.integral_const,
      sub_zero,Complex.real_smul,base] at id
    rw [rawCurve,id,add_sub_cancel]
  rw [eq] at sy base per vel
  exact ⟨sc,sy,base,per,vel⟩

def rawNormal (f : ℝ → ℝ → ℝ) (s x : ℝ) : ℂ :=
  let v := direction (f s x) - centreDir f s
  Complex.I * ((‖v‖⁻¹:ℝ):ℂ) * v

def rawForce (f : ℝ → ℝ → ℝ) (ρ : ℝ → ℝ) (s x : ℝ) : ℝ :=
  let k := labelCurvature (ρ s) (centreDir f s) (f s)
  let D := labelDeriv (ρ s) (centreDir f s) (f s)
  D (D k) x + k x ^ 3 / 2

/-- A formula involving only integrals and derivatives of the angular
data, the radius and the base point. No arclength change of variables. -/
def rawMass (f : ℝ → ℝ → ℝ) (ρ : ℝ → ℝ) (b : ℝ → ℂ) (c s : ℝ) : ℝ :=
  ∫ x in (0:ℝ)..period,
    (inner ℝ (deriv (fun a => rawCurve f ρ b a x) s) (rawNormal f s x) -
      c * rawForce f ρ s x)^2 * (ρ s * ‖direction (f s x)-centreDir f s‖)

theorem raw_defect (sf : ContDiff ℝ ∞ (Function.uncurry f))
    (sr : ContDiff ℝ ∞ ρ) (sb : ContDiff ℝ ∞ b) (pf : ∀ s, Function.Periodic (f s) period)
    {s : ℝ} (hp : 0 < ρ s) (small : ‖centreDir f s‖ < 1) (c : ℝ) :
    defectMass (rawCurve f ρ b) c s = rawMass f ρ b c s := by
  have vel := (raw_properties sf sr sb pf).2.2.2.2 s
  have sm : ContDiff ℝ ∞ (f s) := sf.comp (contDiff_const.prodMk contDiff_id)
  have sp (x : ℝ) : speed (rawCurve f ρ b s) x = ρ s * ‖direction (f s x)-centreDir f s‖ := by
    rw [speed,(vel x).deriv,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
  have no (x : ℝ) : normal (rawCurve f ρ b s) x = rawNormal f s x := by
    rw [normal,Flow.tangent,arcDerivative,sp,(vel x).deriv,Complex.real_smul,rawNormal]
    rw [Complex.ofReal_inv,Complex.ofReal_mul,Complex.ofReal_inv]
    have pos : (ρ s:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
    field_simp [pos]
  unfold defectMass rawMass
  apply intervalIntegral.integral_congr
  intro x _
  have fo : force (rawCurve f ρ b s) x = rawForce f ρ s x := label_force hp small sm vel x
  simp only [defect,no x,fo,sp x]

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.raw_properties
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.raw_defect
