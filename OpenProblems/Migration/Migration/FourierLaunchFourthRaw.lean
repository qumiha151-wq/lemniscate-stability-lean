import Migration.ReferencePhaseCurvature

noncomputable section
namespace MigrationGeometry.RestartDuhamel.ExactInitial

private abbrev a : ℝ := 113680087014457274194441/40564819207303340847894502572032
private abbrev b : ℝ := 69782410448738776397108433/10384593717069655257060992658440192
private abbrev thirdModes := (((referenceModes.map diffMode).map diffMode).map diffMode)
def rawFourth (x : ℝ) := series (thirdModes.map diffMode) x/70368744177664 +
    a*Real.sin x + 331776*b*Real.cos (24*x)

theorem third_deriv (x : ℝ) : HasDerivAt rawThird (rawFourth x) x := by
  have m : HasDerivAt (fun y : ℝ=>24*y) 24 x := by simpa using (hasDerivAt_id x).const_mul 24
  have s := (series_derivative thirdModes x).div_const 70368744177664
  apply ((s.sub ((Real.hasDerivAt_cos x).const_mul a)).add (m.sin.const_mul (13824*b))).congr_deriv
  unfold rawFourth
  ring

set_option maxRecDepth 8192 in
theorem fourth_mass : totalAmplitude (thirdModes.map diffMode) ≤ 40000000000*70368744177664 := by
  decide +kernel

theorem fourth_bound (x : ℝ) : |rawFourth x| ≤ 41000000000 := by
  have h : (totalAmplitude (thirdModes.map diffMode):ℝ) ≤ 40000000000*70368744177664 := by
    exact_mod_cast fourth_mass
  obtain ⟨lo,hi⟩ := abs_le.mp ((series_bound _ x).trans h)
  unfold rawFourth a b
  exact abs_le.mpr ⟨by linarith only [lo,Real.neg_one_le_sin x,Real.neg_one_le_cos (24*x)],
    by linarith only [hi,Real.sin_le_one x,Real.cos_le_one (24*x)]⟩

end MigrationGeometry.RestartDuhamel.ExactInitial
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.fourth_bound
