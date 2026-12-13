import Migration.LocalEncodeBase

noncomputable section
namespace MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Archive
open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric AngleRecovery.Parametric.LocalRate
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

variable (a : Archive)

/-- The phase at a knot, without its common half turn. -/
def encodedKnot (j : ℕ) : Series :=
  if j = 0 then encodeEnd
  else if j = 454 then encodeLayers 114 scalarHigh scalarLow
  else encodeLayers (a.inner j).d (a.inner j).hi (a.inner j).lo

def encodedRow (j : ℕ) (i : Fin (a.tail j).length) : Series :=
  let u := (a.tails j)[i.val]'(by simpa only [tail,List.length_map] using i.isLt)
  encodeLayers u.d u.hi u.lo

/-- A joint finite power/Fourier series. At y=-1 the first knot
is j+1, at y=1 the second knot is j. -/
def encoded (j : ℕ) : Series :=
  encodeBlend (a.encodedKnot (j+1)) (a.encodedKnot j) ++ encodeTail (a.encodedRow j)

theorem val_encodedKnot (j : ℕ) (y x : ℝ) :
    val (a.encodedKnot j) y x = Complex.ofReal (a.knot j x - Real.pi) := by
  unfold encodedKnot knot
  split
  · exact val_encodeEnd y x
  split <;> rw [val_encodeLayers,twoLayerPhase,add_sub_cancel_right] <;> rfl

theorem val_encodedRow (j : ℕ) (i : Fin (a.tail j).length) (y x : ℝ) :
    val (a.encodedRow j i) y x = Complex.ofReal ((a.tail j).get i x) := by
  unfold encodedRow
  dsimp only
  rw [val_encodeLayers]
  simp only [tail,List.get_eq_getElem,List.getElem_map]

theorem val_encoded (j : ℕ) (y x : ℝ) :
    val (a.encoded j) y x = Complex.ofReal
      ((1-y)/2 * (a.knot (j+1) x - Real.pi) + (1+y)/2 * (a.knot j x - Real.pi) +
        ∑ i : Fin (a.tail j).length, pathWeight i.val y * (a.tail j).get i x) := by
  rw [encoded,val_append,val_encodeBlend,val_encodedKnot,val_encodedKnot,val_encodeTail]
  simp only [val_encodedRow,Complex.ofReal_sum,Complex.ofReal_add,Complex.ofReal_mul,
    Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_ofNat]

/-- Evaluation at the native time of the path. The imaginary part
vanishes exactly, including at the two archived endpoint spectra. -/
theorem encoded_real (j : ℕ) (s x : ℝ) :
    val (a.encoded j) (1-2*s/LabelRate.h (453-j)) x = Complex.ofReal (a.p j s x - Real.pi) := by
  rw [val_encoded,p,path]
  congr 1
  ring

theorem encoded_at {j : ℕ} (hj : j ≤ 453) (y x : ℝ) :
    a.p j ((1-y)/2*LabelRate.h (453-j)) x = (val (a.encoded j) y x).re + Real.pi := by
  have hp := (LabelRate.h_pos (453-j) (by omega)).ne'
  have e := a.encoded_real j ((1-y)/2*LabelRate.h (453-j)) x
  rw [show 1-2*((1-y)/2*LabelRate.h (453-j))/LabelRate.h (453-j) = y by
    field_simp; ring] at e
  rw [e,Complex.ofReal_re,sub_add_cancel]

theorem encoded_eq {j : ℕ} (hj : j ≤ 453) (s x : ℝ) :
    a.p j s x = (val (a.encoded j) (1-2*s/LabelRate.h (453-j)) x).re + Real.pi := by
  have hp := (LabelRate.h_pos (453-j) (by omega)).ne'
  rw [← a.encoded_at hj,show (1-(1-2*s/LabelRate.h (453-j)))/2*LabelRate.h (453-j) = s by
    field_simp; ring]

end MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Archive
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Archive.val_encodedKnot
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Archive.val_encodedRow
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Archive.val_encoded
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Archive.encoded_real
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Archive.encoded_eq
