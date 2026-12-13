import Migration.LabelJoin

noncomputable section
open Set MeasureTheory
open scoped ContDiff
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
open PhysicalModes GeometricRate

def flatPrimitive (q : ℝ → ℝ) (x : ℝ) : ℂ :=
  (∫ u in (0:ℝ)..x, direction (q u)) -
    (x:ℂ)*((period:ℂ)⁻¹ * ∫ u in (0:ℝ)..period, direction (q u))

def meanOffset (q : ℝ → ℝ) : ℂ :=
  (period:ℂ)⁻¹ * ∫ x in (0:ℝ)..period, flatPrimitive q x

/-- The base point of a closed primitive with prescribed parameter mean. -/
def atOrigin (q : ℝ → ℝ) (r : ℝ) (c : ℂ) : ℂ := c - (r:ℂ)*meanOffset q

variable {f : ℝ → ℝ → ℝ} {ρ : ℝ → ℝ} {C : ℝ → ℂ}

theorem flatPrimitive_smooth (sf : ContDiff ℝ ∞ (Function.uncurry f)) :
    ContDiff ℝ ∞ (Function.uncurry (fun s => flatPrimitive (f s))) := by
  have v : ContDiff ℝ ∞ (Function.uncurry (fun s x => direction (f s x))) :=
    ((Complex.ofRealCLM.contDiff.comp sf).mul contDiff_const).cexp
  have h := complex_primitive v
  exact h.sub ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul
    (contDiff_const.mul (h.comp (contDiff_fst.prodMk (contDiff_const (c:=period))))))

theorem meanOffset_smooth (sf : ContDiff ℝ ∞ (Function.uncurry f)) :
    ContDiff ℝ ∞ (fun s => meanOffset (f s)) := by
  have h := complex_primitive (v:=fun s => flatPrimitive (f s)) (flatPrimitive_smooth sf)
  exact contDiff_const.mul (h.comp (contDiff_id.prodMk (contDiff_const (c:=period))))

theorem atOrigin_smooth (sf : ContDiff ℝ ∞ (Function.uncurry f))
    (sr : ContDiff ℝ ∞ ρ) (sc : ContDiff ℝ ∞ C) :
    ContDiff ℝ ∞ (fun s => atOrigin (f s) (ρ s) (C s)) :=
  sc.sub ((Complex.ofRealCLM.contDiff.comp sr).mul (meanOffset_smooth sf))

theorem origin_mean_complex (P : Panel) {s : ℝ} {c : ℂ}
    (eq : P.b s = atOrigin (P.f s) (P.ρ s) c) :
    (∫ x in (0:ℝ)..period, P.Y s x) = (period:ℂ)*c := by
  have cp : Continuous (flatPrimitive (P.f s)) :=
    (flatPrimitive_smooth P.sf).continuous.comp (continuous_const.prodMk continuous_id)
  have hi : IntervalIntegrable (fun x => (P.ρ s:ℂ)*flatPrimitive (P.f s) x) volume 0 period :=
    (continuous_const.mul cp).intervalIntegrable ..
  change (∫ x in (0:ℝ)..period, P.b s + (P.ρ s:ℂ)*flatPrimitive (P.f s) x) = _
  rw [intervalIntegral.integral_add intervalIntegrable_const hi,intervalIntegral.integral_const,
    sub_zero,Complex.real_smul,intervalIntegral.integral_const_mul,eq,atOrigin,meanOffset]
  have hp := Complex.ofReal_ne_zero.mpr period_pos.ne'
  field_simp
  ring

theorem origin_mean (P : Panel) {s : ℝ} {c : ℂ}
    (eq : P.b s = atOrigin (P.f s) (P.ρ s) c) :
    (∫ x in (0:ℝ)..period, (P.Y s x).im) = period*c.im := by
  have cy : Continuous (P.Y s) :=
    (raw_properties P.sf P.sr P.sb P.pf).2.1.continuous.comp (continuous_const.prodMk continuous_id)
  have h := Complex.imCLM.intervalIntegral_comp_comm (μ:=volume) (a:=0) (b:=period)
    (cy.intervalIntegrable ..)
  rw [origin_mean_complex P eq] at h
  simpa only [Function.comp_apply,Complex.imCLM_apply,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero] using h

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric

namespace MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun
open MigrationGeometry.RestartDuhamel
open PhysicalModes GeometricRate ExactInitial AngleRecovery.Parametric

theorem atOrigin_initial :
    atOrigin rawInitial 8 (Complex.I*(9/40)) = curve 0 := by
  have turn (x : ℝ) : direction (rawInitial x) = -ExactInitial.field x := by
    simp [rawInitial,ExactInitial.field,direction,Complex.ofReal_add,
      add_mul,Complex.exp_add,Complex.exp_pi_mul_I]
  have rev (x : ℝ) : flatPrimitive rawInitial x = -ExactInitial.primitive x := by
    simp only [flatPrimitive,turn,intervalIntegral.integral_neg,ExactInitial.primitive,
      discarded,ExactInitial.average,Complex.real_smul,Complex.ofReal_inv]
    ring
  have h : meanOffset rawInitial = -ExactInitial.average ExactInitial.primitive := by
    simp only [meanOffset,rev,intervalIntegral.integral_neg,ExactInitial.average,
      Complex.real_smul,Complex.ofReal_inv,mul_neg]
  change _ = ExactInitial.center - (8:ℂ)*ExactInitial.primitive 0
  rw [atOrigin,h,ExactInitial.center]
  simp [show ExactInitial.primitive 0 = 0 by simp [ExactInitial.primitive]]

end MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.atOrigin_smooth
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.origin_mean_complex
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.origin_mean
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.atOrigin_initial
