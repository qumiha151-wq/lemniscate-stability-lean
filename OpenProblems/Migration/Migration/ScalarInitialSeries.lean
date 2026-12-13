import Migration.LabelInitial

noncomputable section
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
open ExactInitial GeometricRate
set_option backward.isDefEq.respectTransparency false

/-- Convert an unnormalized one-sided complex Fourier row to a real
cosine/sine row. The zero coefficient occurs only once. -/
def asTrig (m : Mode) : Mode :=
  if m.1 = 0 then (0,m.2.1,0) else (m.1,2*m.2.1,-2*m.2.2)

def oneSide (rows : List Mode) := series (rows.map asTrig)

def twoLayerPhase (d : ℕ) (hi lo : List Mode) (x : ℝ) : ℝ :=
  (oneSide hi x + oneSide lo x) / 2^d + Real.pi

theorem oneSide_apply (rows : List Mode) (x : ℝ) :
    oneSide rows x = (rows.map fun m =>
      if m.1 = 0 then (m.2.1:ℝ) else
        2 * ((((m.2.1 : ℂ) + (m.2.2 : ℂ) * Complex.I) * direction ((m.1:ℝ)*x)).re)).sum := by
  unfold oneSide series
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  rintro ⟨k,a,b⟩ _
  by_cases e : k = 0
  · simp [e,asTrig]
  simp only [Function.comp_apply,asTrig,if_neg e,direction,Complex.mul_re,Complex.mul_im,
    Complex.add_re,Complex.add_im,Complex.intCast_re,Complex.intCast_im,
    Complex.I_re,Complex.I_im,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]
  push_cast
  ring

theorem oneSide_append (u v : List Mode) (x : ℝ) :
    oneSide (u++v) x = oneSide u x + oneSide v x := by
  simp only [oneSide,series,List.map_append,List.sum_append]

def scaleRow (m : ℤ) (r : Mode) : Mode := (r.1, m*r.2.1, m*r.2.2)

theorem series_scaleRow (m : ℤ) (rows : List Mode) (x : ℝ) :
    series (rows.map (scaleRow m)) x = m * series rows x := by
  induction rows with
  | nil => simp [series]
  | cons a l ih =>
    unfold series at *
    rw [List.map_cons,List.map_cons,List.sum_cons,ih,List.map_cons,List.sum_cons]
    simp only [scaleRow,Int.cast_mul]
    ring

/-- Separate a finite set of exceptional frequencies, preserving every
occurrence. This also applies when distinct layers overlap. -/
theorem series_split (selected : ℕ → Bool) (rows : List Mode) (x : ℝ) :
    series rows x =
      series (rows.filter fun r => selected r.1) x +
      series (rows.filter fun r => !(selected r.1)) x := by
  induction rows with
  | nil => simp [series]
  | cons a l ih =>
    unfold series at *
    cases e : selected a.1 <;>
      simp only [List.filter_cons,e,Bool.not_false,Bool.not_true,Bool.false_eq_true,
        if_false,if_true,List.map_cons,List.sum_cons,ih] <;> ring

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.oneSide_apply
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.oneSide_append
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.series_scaleRow
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.series_split
