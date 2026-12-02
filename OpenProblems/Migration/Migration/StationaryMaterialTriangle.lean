import Migration.PhysicalMaterialSpiral

noncomputable section
namespace MigrationGeometry.SpiralMaterial

/-- Each point of the centered square with half-side 3/20 has strictly
positive barycentric coordinates in the three validated stationary boxes. -/
theorem stationary_boxes_contain_square {ax ay bx by' cx cy x y : ℝ}
    (Ax : -1/100≤ax ∧ ax≤4/100) (Ay : -127/100≤ay ∧ ay≤ -122/100)
    (Bx : -528/100≤bx ∧ bx≤ -523/100) (By : 41/100≤by' ∧ by'≤46/100)
    (Cx : 553/100≤cx ∧ cx≤558/100) (Cy : 18/100≤cy ∧ cy≤23/100)
    (sx : -3/20≤x ∧ x≤3/20) (sy : -3/20≤y ∧ y≤3/20) :
    ∃u v w : ℝ,0<u ∧ 0<v ∧ 0<w ∧ u+v+w=1 ∧
        u*ax+v*bx+w*cx=x ∧ u*ay+v*by'+w*cy=y := by
  let A := (cx-x)*(by'-y)-(cy-y)*(bx-x)
  let B := (ax-x)*(cy-y)-(ay-y)*(cx-x)
  let C := (bx-x)*(ay-y)-(by'-y)*(ax-x)
  have Apos : 0<A := by
    dsimp [A]
    have p := mul_pos (show 0<cx-x by linarith [Cx.1,sx.2]) (show 0<by'-y by linarith [By.1,sy.2])
    have q := mul_neg_of_pos_of_neg (show 0<cy-y by linarith [Cy.1,sy.2]) (show bx-x<0 by linarith [Bx.2,sx.1])
    linarith only [p,q]
  have Bpos : 0<B := by
    dsimp [B]
    have p := mul_nonneg (show 0≤(ax-x)+1 by linarith [Ax.1,sx.2]) (show 0≤cy-y by linarith [Cy.1,sy.2])
    have q := mul_nonneg (show 0≤y-ay-1 by linarith [Ay.2,sy.1]) (show 0≤cx-x by linarith [Cx.1,sx.2])
    nlinarith only [p,q,Cx.1,Cy.2,sx.2,sy.1]
  have Cpos : 0<C := by
    dsimp [C]
    have p := mul_nonneg (show 0≤1-(ax-x) by linarith [Ax.2,sx.1]) (show 0≤by'-y by linarith [By.1,sy.2])
    have q := mul_nonneg (show 0≤y-ay-1 by linarith [Ay.2,sy.1]) (show 0≤x-bx by linarith [Bx.2,sx.1])
    nlinarith only [p,q,Bx.2,By.2,sx.1,sy.1]
  let D:=A+B+C
  have dp : 0<D := by dsimp [D]; linarith only [Apos,Bpos,Cpos]
  refine ⟨A/D,B/D,C/D,div_pos Apos dp,div_pos Bpos dp,div_pos Cpos dp,?_,?_,?_⟩
  · rw [←add_div,←add_div,div_self dp.ne']
  · field_simp [dp.ne']; dsimp [D,A,B,C]; ring
  · field_simp [dp.ne']; dsimp [D,A,B,C]; ring

end MigrationGeometry.SpiralMaterial
#print axioms MigrationGeometry.SpiralMaterial.stationary_boxes_contain_square

