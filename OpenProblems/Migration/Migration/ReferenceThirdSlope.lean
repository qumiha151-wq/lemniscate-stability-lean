import Migration.ReferenceSlopeBounds

noncomputable section
namespace MigrationGeometry.RestartDuhamel.ExactInitial

private abbrev a : ℝ := 113680087014457274194441/40564819207303340847894502572032
private abbrev b : ℝ := 69782410448738776397108433/10384593717069655257060992658440192
private abbrev secondModes := (referenceModes.map diffMode).map diffMode

def rawThird (x : ℝ) := series (secondModes.map diffMode) x/70368744177664 -
    a*Real.cos x + 13824*b*Real.sin (24*x)

theorem second_deriv (x : ℝ) : HasDerivAt rawSecond (rawThird x) x := by
  have m : HasDerivAt (fun y : ℝ => 24*y) 24 x := by simpa using (hasDerivAt_id x).const_mul 24
  have s := (series_derivative secondModes x).div_const 70368744177664
  apply ((s.sub ((Real.hasDerivAt_sin x).const_mul a)).sub (m.cos.const_mul (576*b))).congr_deriv
  unfold rawThird
  ring

set_option maxRecDepth 8192 in
theorem third_mass : totalAmplitude (secondModes.map diffMode) ≤ 62200390*70368744177664 := by
  decide +kernel

theorem third_bound (x : ℝ) : |rawThird x| ≤ 70000000 := by
  have h : (totalAmplitude (secondModes.map diffMode) : ℝ) ≤ 62200390*70368744177664 := by
    exact_mod_cast third_mass
  obtain ⟨lo,hi⟩ := abs_le.mp ((series_bound _ x).trans h)
  unfold rawThird a b
  exact abs_le.mpr ⟨by linarith only [lo,Real.cos_le_one x,Real.neg_one_le_sin (24*x)],
    by linarith only [hi,Real.neg_one_le_cos x,Real.sin_le_one (24*x)]⟩

theorem second_lipschitz (x y : ℝ) : |rawSecond x-rawSecond y| ≤ 70000000*|x-y| :=
  (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (second_deriv z).hasDerivWithinAt) (fun z _ => third_bound z) (Set.mem_univ y) (Set.mem_univ x)

end MigrationGeometry.RestartDuhamel.ExactInitial
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.second_lipschitz
