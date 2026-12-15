import Migration.CubicMean
import Migration.CubicSmall
import Migration.CubicRenormalize

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun
open MigrationGeometry.RestartDuhamel
open Flow PhysicalModes OneSided Quarter ExactInitial GeometricRate AngleRecovery
open AngleRecovery.Parametric AngularPiece LocalRate
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

namespace Archive

/-- The tests used to bound the chord require no coordinate projection. -/
structure Evidence (a : Archive) : Prop where
  checks : a.Checks
  moment : a.MomentsOK Book.accounts
  short : ∀ i ≤ 453, (a.tail i).length ≤ 15

def chordSize (a : Archive) (i : ℕ) (x : ℝ) :=
  Real.exp (logFit i x)*‖centreDir (a.p i) x‖

theorem smooth_angle (a : Archive) (i : ℕ) :
    ContDiff ℝ ∞ (Function.uncurry (a.p i)) :=
  path_smooth _ (a.knot_smooth (i+1)) (a.knot_smooth i) (a.tail_smooth i)

theorem angle_periodic (a : Archive) (i : ℕ) (s : ℝ) :
    Function.Periodic (a.p i s) period :=
  path_periodic _ (a.knot_periodic (i+1)) (a.knot_periodic i) (a.tail_periodic i) s

variable {a : Archive} {i : ℕ} {s : ℝ}

theorem chord_lower (a : Archive) (hi : i ≤ 453) (hs : s ∈ Icc 0 (LabelRate.h (453-i))) :
    ‖centreDir (a.p i) s‖ ≤ 2*a.chordSize i s := by
  unfold chordSize
  linarith only [mul_le_mul_of_nonneg_right (exp_bounds hi hs).1
    (norm_nonneg (centreDir (a.p i) s))]

theorem Evidence.single (t : a.Evidence) (hi : i ≤ 453)
    (edge : a.chordSize i (LabelRate.h (453-i)) ≤ 1/10)
    (hs : s ∈ Icc 0 (LabelRate.h (453-i))) :
    a.chordSize i s ≤ a.chordSize i (LabelRate.h (453-i)) + 1/10000 := by
  let S := LabelRate.h (453-i)
  have hp : 0 < S := LabelRate.h_pos _ (by omega)
  have endpt : ‖centreDir (a.p i) S‖ < 1 := (a.chord_lower hi (right_mem_Icc.mpr hp.le)).trans_lt
    (by linarith only [edge])
  obtain ⟨q,V,W,c⟩ := t.checks i hi
  have sf := a.smooth_angle i
  apply scaled_change hp hs (e:=logFit i) (g:=centreDir (a.p i))
  intro v hv
  obtain ⟨d,b⟩ := unprojected_error hp sf (a.angle_periodic i) endpt
    (a.encoded_eq hi) (Book.sheet.pos _ hi) (a.load_degree i (t.short i hi)) (t.moment _ hi) v hv
  apply scaled_deriv (trial_speed hp (u:=(Twin.row i).E)) d hp (exp_bounds hi hv).2
    (mean_at_most_one (a.p i) v) _ (b.trans (Book.peak_allowance hi))
  have hy : |1-2*v/S| ≤ 1 := by
    have k : 2*v/S ≤ 2 := (div_le_iff₀ hp).mpr (by linarith [hv.2])
    have z : 0 ≤ 2*v/S := div_nonneg (by linarith [hv.1]) hp.le
    rw [abs_le]
    constructor <;> linarith
  have sv : ContDiff ℝ ∞ (a.p i v) := sf.comp (contDiff_const.prodMk contDiff_id)
  have e := (c.at_point hp hy sv (a.encoded_eq hi v)).1
  rw [show (1+(1-2*v/S))/2 = 1-v/S by ring] at e
  rw [mul_sub,mul_div_cancel₀ _ hp.ne',abs_le]
  change |S*logRate (a.p i v)+(Twin.row i).E.slope (1-v/S)| ≤ 1/50000 at e
  constructor <;> linarith only [(abs_le.mp e).1,(abs_le.mp e).2]
end Archive

end MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Archive.smooth_angle
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Archive.angle_periodic
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Archive.chord_lower
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Archive.Evidence.single
