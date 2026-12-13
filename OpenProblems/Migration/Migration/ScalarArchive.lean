import Migration.ScalarPath
import Migration.ScalarModes

noncomputable section
open Set
open scoped ContDiff
namespace MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun
open MigrationGeometry.RestartDuhamel
open PhysicalModes AngleRecovery.Parametric
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- A one-sided Fourier spectrum held in two exact dyadic layers. -/
structure Spectrum where
  d : ℕ
  hi : List ExactInitial.Mode
  lo : List ExactInitial.Mode

/-- Only interior knots and Chebyshev tails are free data.
The terminal and launch angles are fixed by the endpoint certificates. -/
structure Archive where
  inner : ℕ → Spectrum
  tails : ℕ → List Spectrum

namespace Archive
variable (a : Archive)

def knot (j : ℕ) : ℝ → ℝ :=
  if j = 0 then Fejer.endAngle
  else if j = 454 then twoLayerPhase 114 scalarHigh scalarLow
  else twoLayerPhase (a.inner j).d (a.inner j).hi (a.inner j).lo

/-- The half turn is added at knots, never to the higher time modes. -/
def tail (j : ℕ) : List (ℝ → ℝ) :=
  (a.tails j).map fun u => twoLayerTail u.d u.hi u.lo

def p (j : ℕ) : ℝ → ℝ → ℝ :=
  path (LabelRate.h (453-j)) (a.knot (j+1)) (a.knot j) (a.tail j)

def Small : Prop := ∀ j ≤ 453, ∀ s ∈ Icc 0 (LabelRate.h (453-j)),
  ‖centreDir (a.p j) s‖ ≤ 2/3

theorem knot_smooth (j : ℕ) : ContDiff ℝ ∞ (a.knot j) := by
  unfold knot
  split
  · exact Fejer.end_smooth
  split <;> exact twoLayer_smooth ..

theorem knot_periodic (j : ℕ) : Function.Periodic (a.knot j) period := by
  unfold knot
  split
  · exact Fejer.end_periodic
  split <;> exact twoLayer_periodic _ _ _

theorem tail_smooth (j : ℕ) : ∀ f ∈ a.tail j, ContDiff ℝ ∞ f := by
  intro f hf
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp hf
  exact twoLayerTail_smooth ..

theorem tail_periodic (j : ℕ) : ∀ f ∈ a.tail j, Function.Periodic f period := by
  intro f hf
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp hf
  exact twoLayerTail_periodic _ _ _

variable (small : a.Small)
include small

private def piece (i : ℕ) (hi : i ≤ 453) : AngularPiece :=
  path_piece (LabelRate.h_pos (453-i) (by omega))
    (a.knot_smooth (i+1)) (a.knot_smooth i) (a.tail_smooth i)
    (a.knot_periodic (i+1)) (a.knot_periodic i) (a.tail_periodic i)
    (fun s hs => nc_of_centre (a.p i) s ((small i hi s hs).trans_lt (by norm_num)))

/-- A total family for the reconstruction lemmas. Only indices 0 to 453
are used, and the auxiliary indices repeat the terminal panel. -/
def pieces (i : ℕ) : AngularPiece :=
  if hi : i ≤ 453 then a.piece small i hi else a.piece small 0 (by decide)

theorem widths (i : ℕ) (hi : i ≤ 453) :
    (a.pieces small i).S = LabelRate.h (453-i) := by
  rw [pieces,dif_pos hi]
  rfl

theorem angles (i : ℕ) (hi : i ≤ 453) :
    (a.pieces small i).f = a.p i := by
  rw [pieces,dif_pos hi]
  rfl

theorem small_ico (i : ℕ) (hi : i ≤ 453) (s : ℝ) (hs : s ∈ Ioc 0 (a.pieces small i).S) :
    ‖centreDir (a.pieces small i).f s‖ ≤ 2/3 := by
  rw [a.widths small i hi] at hs
  rw [a.angles small i hi]
  exact small i hi s (Ioc_subset_Icc_self hs)

theorem starts (i : ℕ) (hi : i ≤ 453) :
    (a.pieces small i).f 0 = a.knot i := by
  rw [a.angles small i hi,p,path_zero]

theorem ends (i : ℕ) (hi : i ≤ 453) :
    (a.pieces small i).f (a.pieces small i).S = a.knot (i+1) := by
  rw [a.angles small i hi,a.widths small i hi,p,
    path_end (LabelRate.h_pos (453-i) (by omega))]

theorem seams (i : ℕ) (hi : i < 453) :
    (a.pieces small i).f (a.pieces small i).S = (a.pieces small (i+1)).f 0 :=
  (a.ends small i hi.le).trans (a.starts small (i+1) hi).symm

theorem raw : (a.pieces small 453).f (a.pieces small 453).S = rawInitial := by
  rw [a.ends small 453 le_rfl]
  exact scalar_initial

theorem profile : (a.pieces small 0).f 0 = Fejer.endAngle := a.starts small 0 (by decide)

end Archive
end MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun

#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Archive.pieces
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Archive.widths
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Archive.angles
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Archive.small_ico
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Archive.seams
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Archive.raw
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Archive.profile
