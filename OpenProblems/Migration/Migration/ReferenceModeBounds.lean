import Migration.ReferenceGeometry

noncomputable section
namespace MigrationGeometry.RestartDuhamel.ExactInitial

def diffMode (m:Mode) : Mode := (m.1,(m.1:ℤ)*m.2.2,-((m.1:ℤ)*m.2.1))
def totalAmplitude (v:List Mode) : ℤ := (v.map (fun m=>|m.2.1|+|m.2.2|)).sum

private theorem cons_series (m:Mode) (v:List Mode) (x:ℝ):
    series (m::v) x=(m.2.1:ℝ)*Real.cos (m.1*x)+(m.2.2:ℝ)*Real.sin (m.1*x)+series v x:=by
  simp [series]

theorem series_derivative (v:List Mode) (x:ℝ):HasDerivAt (series v) (series (v.map diffMode) x) x:=by
  induction v with
  | nil => exact hasDerivAt_const x 0
  | cons m v ih =>
    have dm:HasDerivAt (fun y:ℝ=>(m.1:ℝ)*y) m.1 x:=by simpa using (hasDerivAt_id x).const_mul (m.1:ℝ)
    have s:=((dm.cos.const_mul (m.2.1:ℝ)).add (dm.sin.const_mul (m.2.2:ℝ))).add ih
    rw [show series (m::v)=_ from funext (cons_series m v)]
    apply s.congr_deriv
    simp only [List.map_cons,cons_series,diffMode,Int.cast_mul,Int.cast_neg,Int.cast_natCast]
    ring

theorem series_bound (v:List Mode) (x:ℝ):|series v x|≤(totalAmplitude v:ℝ):=by
  induction v with
  | nil=>simp [series,totalAmplitude]
  | cons m v ih=>
    rw [cons_series]
    have ac: |(m.2.1:ℝ)*Real.cos (m.1*x)|≤|(m.2.1:ℝ)|:=by
      rw [abs_mul];exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩)
    have as': |(m.2.2:ℝ)*Real.sin (m.1*x)|≤|(m.2.2:ℝ)|:=by
      rw [abs_mul];exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr ⟨Real.neg_one_le_sin _,Real.sin_le_one _⟩)
    have tr:=abs_add_le ((m.2.1:ℝ)*Real.cos (m.1*x)+(m.2.2:ℝ)*Real.sin (m.1*x)) (series v x)
    have tr':=abs_add_le ((m.2.1:ℝ)*Real.cos (m.1*x)) ((m.2.2:ℝ)*Real.sin (m.1*x))
    change _≤((|m.2.1|+|m.2.2|+totalAmplitude v:ℤ):ℝ)
    push_cast
    linarith only [tr,tr',ac,as',ih]

set_option maxRecDepth 8192 in
theorem first_mass : totalAmplitude (referenceModes.map diffMode) ≤ 1115*70368744177664 := by decide +kernel

set_option maxRecDepth 8192 in
theorem second_mass : totalAmplitude ((referenceModes.map diffMode).map diffMode) ≤ 216343*70368744177664 := by decide +kernel

end MigrationGeometry.RestartDuhamel.ExactInitial
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.second_mass
