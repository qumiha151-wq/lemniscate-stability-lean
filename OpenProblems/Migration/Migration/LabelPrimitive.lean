import Migration.LabelAngle
import Migration.VariationPlane

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
open GeometricRate PhysicalModes
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

/-- Joint smoothness of a complex spatial primitive. -/
theorem complex_primitive {v : ℝ → ℝ → ℂ} (sm : ContDiff ℝ ∞ (Function.uncurry v)) :
    ContDiff ℝ ∞ (fun z : Plane => ∫ x in (0:ℝ)..z.2, v z.1 x) := by
  let U := fun z : Plane => ∫ x in (0:ℝ)..z.2, v z.1 x
  have p := (PlaneJets.frozen (H:=0) sm 0).space
  have cr : ContDiff ℝ ∞ (fun z => (U z).re) :=
    p.re.regular.slice_smooth (t:=0) ⟨le_rfl,le_rfl⟩
  have ci : ContDiff ℝ ∞ (fun z => (U z).im) :=
    p.im.regular.slice_smooth (t:=0) ⟨le_rfl,le_rfl⟩
  convert (Complex.ofRealCLM.contDiff.comp cr).add
    ((Complex.ofRealCLM.contDiff.comp ci).mul (contDiff_const (c:=Complex.I))) using 1
  funext z
  exact (Complex.re_add_im (U z)).symm

def centreDir (f : ℝ → ℝ → ℝ) (s : ℝ) : ℂ :=
  (period:ℂ)⁻¹ * ∫ x in (0:ℝ)..period, direction (f s x)

/-- Subtract the exact period mean before taking the primitive. The
resulting closed family has the prescribed base point and velocity. -/
theorem projected_primitive {f : ℝ → ℝ → ℝ} {ρ : ℝ → ℝ} {b : ℝ → ℂ}
    (sf : ContDiff ℝ ∞ (Function.uncurry f)) (sr : ContDiff ℝ ∞ ρ)
    (sb : ContDiff ℝ ∞ b) (pf : ∀ s, Function.Periodic (f s) period) :
    ContDiff ℝ ∞ (centreDir f) ∧ ∃ Y : ℝ → ℝ → ℂ, ContDiff ℝ ∞ (Function.uncurry Y) ∧
      (∀ s, Y s 0 = b s) ∧ (∀ s, Function.Periodic (Y s) period) ∧
      ∀ s x, HasDerivAt (Y s) ((ρ s:ℂ)*(direction (f s x)-centreDir f s)) x := by
  let v := fun s x => direction (f s x)
  let A := fun s y => ∫ x in (0:ℝ)..y, v s x
  let Y := fun s y => b s + (ρ s:ℂ) * (A s y - (y:ℂ) * centreDir f s)
  have sv : ContDiff ℝ ∞ (Function.uncurry v) :=
    ((Complex.ofRealCLM.contDiff.comp sf).mul contDiff_const).cexp
  have cv (s : ℝ) : Continuous (v s) :=
    sv.continuous.comp (continuous_const.prodMk continuous_id)
  have sa : ContDiff ℝ ∞ (Function.uncurry A) := complex_primitive sv
  have sc : ContDiff ℝ ∞ (centreDir f) :=
    contDiff_const.mul (sa.comp (contDiff_id.prodMk (contDiff_const (c:=period))))
  refine ⟨sc,Y,?_,?_,?_,?_⟩
  · exact (sb.comp contDiff_fst).add ((Complex.ofRealCLM.contDiff.comp (sr.comp contDiff_fst)).mul
      (sa.sub ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul (sc.comp contDiff_fst))))
  · intro s
    simp [Y,A]
  · intro s x
    have pv : Function.Periodic (v s) period := fun u => congrArg direction (pf s u)
    have shift : A s (x+period) = A s x + A s period := by
      simpa only [A,zero_add] using
        pv.intervalIntegral_add_eq_add 0 x (fun a b => (cv s).intervalIntegrable a b)
    have eq : A s period = (period:ℂ) * centreDir f s :=
      (mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr period_pos.ne') (A s period)).symm
    unfold Y
    rw [shift,eq,Complex.ofReal_add]
    ring
  · intro s x
    have d : HasDerivAt (A s) (v s x) x :=
      intervalIntegral.integral_hasDerivAt_right ((cv s).intervalIntegrable 0 x)
        (cv s).stronglyMeasurable.stronglyMeasurableAtFilter (cv s).continuousAt
    apply (((d.sub ((hasDerivAt_id' x).ofReal_comp.mul_const
      (centreDir f s))).const_mul (ρ s:ℂ)).const_add (b s)).congr_deriv
    simp [v]

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.complex_primitive
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.projected_primitive
