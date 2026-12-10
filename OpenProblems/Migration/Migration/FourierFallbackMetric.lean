import Migration.FourierFallbackAngular

noncomputable section
open MeasureTheory
namespace MigrationGeometry.NormalJacobi.Rounding.Input.PhysicalFallbackSix

theorem rescaled_envelope (h : Fin 6) (a : ℝ) (ha : 0<a) (t : ℝ)
    (K W J z d e : ℝ→ℝ) (ck : Continuous K) (cw : Continuous W) (cj : Continuous J)
    (near : ∀y∈Set.Icc 0 (source h).arrays.period,
      |a*K (a*y)-(source h).arrays.spatial .v t y|≤1/100000 ∧
      |a^2*W (a*y)-(source h).arrays.spatial .w t y|≤1/100000 ∧
      |a^3*J (a*y)-(source h).arrays.spatial .j t y|≤1/100000)
    (dz : ∀y,HasDerivAt z (d y) y) (dd : ∀y,HasDerivAt d (e y) y) (ce : Continuous e)
    (pz : z (a*(source h).arrays.period)=z 0) (pd : d (a*(source h).arrays.period)=d 0) :
    (∫y in (0:ℝ)..a*(source h).arrays.period,a^4*squareForm 0 (K y) (W y) (J y) (z y) (d y) (e y))≤
      RiccatiRows.EarlyFallback.envelope (fallbackRow h)*∫y in (0:ℝ)..a*(source h).arrays.period,(z y)^2 := by
  let L:=(source h).arrays.period
  let E:=RiccatiRows.EarlyFallback.envelope (fallbackRow h)
  let F:=fun y=>a^4*squareForm 0 (K y) (W y) (J y) (z y) (d y) (e y)
  let B:=fun y=>E*(z y)^2
  have sp (y : ℝ) : HasDerivAt (fun r:ℝ=>a*r) a y := by simpa using (hasDerivAt_id y).const_mul a
  have arg : Continuous (fun y:ℝ=>a*y) := continuous_const.mul continuous_id
  have d₀ (y : ℝ) : HasDerivAt (fun r=>z (a*r)) (a*d (a*y)) y := by
    apply ((dz (a*y)).comp y (sp y)).congr_deriv
    ring
  have d₁ (y : ℝ) : HasDerivAt (fun r=>a*d (a*r)) (a^2*e (a*y)) y := by
    apply (((dd (a*y)).comp y (sp y)).const_mul a).congr_deriv
    ring
  have old:=envelope_bound h t (fun y=>a*K (a*y)) (fun y=>a^2*W (a*y)) (fun y=>a^3*J (a*y))
    (fun y=>z (a*y)) (fun y=>a*d (a*y)) (fun y=>a^2*e (a*y))
    (continuous_const.mul (ck.comp arg)) (continuous_const.mul (cw.comp arg))
    (continuous_const.mul (cj.comp arg)) near d₀ d₁ (continuous_const.mul (ce.comp arg))
    (by simpa only [mul_zero] using pz) (by simp only [mul_zero,pd])
  have pull : (∫y in (0:ℝ)..L,F (a*y))≤∫y in (0:ℝ)..L,B (a*y) := by
    change _≤∫y in (0:ℝ)..L,E*(z (a*y))^2
    rw [intervalIntegral.integral_const_mul E (fun y=>(z (a*y))^2)]
    simpa only [F,L,E,Physical448to453.squareForm_rescale] using old
  have moved:=mul_le_mul_of_nonneg_left pull ha.le
  change a • (∫y in (0:ℝ)..L,F (a*y)) ≤ a • (∫y in (0:ℝ)..L,B (a*y)) at moved
  rw [intervalIntegral.smul_integral_comp_mul_left F,intervalIntegral.smul_integral_comp_mul_left B,mul_zero] at moved
  change _≤∫y in (0:ℝ)..a*L,E*(z y)^2 at moved
  rwa [intervalIntegral.integral_const_mul E (fun y=>(z y)^2)] at moved

end MigrationGeometry.NormalJacobi.Rounding.Input.PhysicalFallbackSix
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.PhysicalFallbackSix.rescaled_envelope
