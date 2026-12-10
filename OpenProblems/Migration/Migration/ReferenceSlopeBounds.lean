import Migration.ReferenceModeBounds

noncomputable section
namespace MigrationGeometry.RestartDuhamel.ExactInitial

private abbrev a:ℝ:=113680087014457274194441/40564819207303340847894502572032
private abbrev b:ℝ:=69782410448738776397108433/10384593717069655257060992658440192
def rawSlope (x:ℝ):=series (referenceModes.map diffMode) x/70368744177664+
  a*Real.cos x-24*b*Real.sin (24*x)
def rawSecond (x:ℝ):=series ((referenceModes.map diffMode).map diffMode) x/70368744177664-
  a*Real.sin x-576*b*Real.cos (24*x)

theorem angle_deriv (x:ℝ):HasDerivAt initialAngle (rawSlope x) x:=by
  have m:HasDerivAt (fun y:ℝ=>24*y) 24 x:=by simpa using (hasDerivAt_id x).const_mul 24
  have s:=(series_derivative referenceModes x).const_add 110290786044583
  apply (((s.div_const 70368744177664).add ((Real.hasDerivAt_sin x).const_mul a)).add
    (m.cos.const_mul b)).congr_deriv
  unfold rawSlope; ring

theorem slope_deriv (x:ℝ):HasDerivAt rawSlope (rawSecond x) x:=by
  have m:HasDerivAt (fun y:ℝ=>24*y) 24 x:=by simpa using (hasDerivAt_id x).const_mul 24
  have s:=(series_derivative (referenceModes.map diffMode) x).div_const 70368744177664
  apply ((s.add ((Real.hasDerivAt_cos x).const_mul a)).sub
    (m.sin.const_mul (24*b))).congr_deriv
  unfold rawSecond; ring

theorem slope_bound (x:ℝ):|rawSlope x|≤1200:=by
  have m:(totalAmplitude (referenceModes.map diffMode):ℝ)≤1115*70368744177664:=by exact_mod_cast first_mass
  obtain ⟨lo,hi⟩:=abs_le.mp ((series_bound _ x).trans m)
  unfold rawSlope a b
  exact abs_le.mpr ⟨by linarith only [lo,Real.neg_one_le_cos x,Real.sin_le_one (24*x)],
    by linarith only [hi,Real.cos_le_one x,Real.neg_one_le_sin (24*x)]⟩

theorem second_bound (x:ℝ):|rawSecond x|≤250000:=by
  have m:(totalAmplitude ((referenceModes.map diffMode).map diffMode):ℝ)≤216343*70368744177664:=
    by exact_mod_cast second_mass
  obtain ⟨lo,hi⟩:=abs_le.mp ((series_bound _ x).trans m)
  unfold rawSecond a b
  exact abs_le.mpr ⟨by linarith only [lo,Real.sin_le_one x,Real.cos_le_one (24*x)],
    by linarith only [hi,Real.neg_one_le_sin x,Real.neg_one_le_cos (24*x)]⟩

theorem angle_lipschitz (x y:ℝ):|initialAngle x-initialAngle y|≤1200*|x-y|:=
  (convex_univ : Convex ℝ (Set.univ:Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _=>(angle_deriv z).hasDerivWithinAt) (fun z _=>slope_bound z) (Set.mem_univ y) (Set.mem_univ x)

theorem slope_lipschitz (x y:ℝ):|rawSlope x-rawSlope y|≤250000*|x-y|:=
  (convex_univ : Convex ℝ (Set.univ:Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _=>(slope_deriv z).hasDerivWithinAt) (fun z _=>second_bound z) (Set.mem_univ y) (Set.mem_univ x)

end MigrationGeometry.RestartDuhamel.ExactInitial
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.slope_lipschitz
