import Migration.FourierPhysicalImmersion

noncomputable section
open MeasureTheory
namespace MigrationGeometry.NormalJacobi.Rounding.Input.Physical448to453

theorem squareForm_rescale (a k w j z z₁ z₂ : ℝ) :
    squareForm 0 (a*k) (a^2*w) (a^3*j) z (a*z₁) (a^2*z₂)=
      a^4*squareForm 0 k w j z z₁ z₂ := by
  unfold squareForm potential
  ring

/-- The spatial comparison may have any positive length ratio. This formula
retains all powers of that ratio in the actual arclength integral. -/
theorem periodic_bound_rescaled (h : Fin 6) (a : ℝ) (ha : 0<a) (t : ℝ)
    (K W J z z₁ z₂ : ℝ→ℝ) (ck : Continuous K) (cw : Continuous W) (cj : Continuous J)
    (near : ∀y∈Set.Icc 0 (source h).arrays.period,
      |a*K (a*y)-(source h).arrays.spatial .v t y|≤1/100000 ∧
      |a^2*W (a*y)-(source h).arrays.spatial .w t y|≤1/100000 ∧
      |a^3*J (a*y)-(source h).arrays.spatial .j t y|≤1/100000)
    (dz : ∀y,HasDerivAt z (z₁ y) y) (dz₁ : ∀y,HasDerivAt z₁ (z₂ y) y) (cz₂ : Continuous z₂)
    (pz : z (a*(source h).arrays.period)=z 0) (pz₁ : z₁ (a*(source h).arrays.period)=z₁ 0) :
    (∫y in (0:ℝ)..a*(source h).arrays.period,a^4*squareForm 0 (K y) (W y) (J y) (z y) (z₁ y) (z₂ y)+
      (1/40-((charge h).total:ℝ)/MixedCertificate.scale)*((z y)^2+a^2*(z₁ y)^2))
      ≤∫y in (0:ℝ)..a*(source h).arrays.period,(z y)^2 := by
  let L:=(source h).arrays.period
  let m:=(1/40:ℝ)-((charge h).total:ℝ)/MixedCertificate.scale
  let F:=fun y=>a^4*squareForm 0 (K y) (W y) (J y) (z y) (z₁ y) (z₂ y)+m*((z y)^2+a^2*(z₁ y)^2)
  have sp (y : ℝ) : HasDerivAt (fun r:ℝ=>a*r) a y := by simpa using (hasDerivAt_id y).const_mul a
  have arg : Continuous (fun y:ℝ=>a*y) := continuous_const.mul continuous_id
  have d₀ (y : ℝ) : HasDerivAt (fun r=>z (a*r)) (a*z₁ (a*y)) y := by
    apply ((dz (a*y)).comp y (sp y)).congr_deriv
    ring
  have d₁ (y : ℝ) : HasDerivAt (fun r=>a*z₁ (a*r)) (a^2*z₂ (a*y)) y := by
    apply (((dz₁ (a*y)).comp y (sp y)).const_mul a).congr_deriv
    ring
  have e:=periodic_bound h t (fun y=>a*K (a*y)) (fun y=>a^2*W (a*y)) (fun y=>a^3*J (a*y))
    (fun y=>z (a*y)) (fun y=>a*z₁ (a*y)) (fun y=>a^2*z₂ (a*y))
    (continuous_const.mul (ck.comp arg)) (continuous_const.mul (cw.comp arg))
    (continuous_const.mul (cj.comp arg)) near d₀ d₁ (continuous_const.mul (cz₂.comp arg))
    (by simpa only [mul_zero] using pz) (by simp only [mul_zero,pz₁])
  have pull : (∫y in (0:ℝ)..L,F (a*y))≤∫y in (0:ℝ)..L,(z (a*y))^2 := by
    simpa only [F,L,m,squareForm_rescale,mul_pow] using e
  have multiplied:=mul_le_mul_of_nonneg_left pull ha.le
  change a • (∫y in (0:ℝ)..L,F (a*y)) ≤ a • (∫y in (0:ℝ)..L,(fun u=>(z u)^2) (a*y)) at multiplied
  rw [intervalIntegral.smul_integral_comp_mul_left F,
    intervalIntegral.smul_integral_comp_mul_left (fun u=>(z u)^2),mul_zero] at multiplied
  exact multiplied

end MigrationGeometry.NormalJacobi.Rounding.Input.Physical448to453
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Physical448to453.periodic_bound_rescaled
