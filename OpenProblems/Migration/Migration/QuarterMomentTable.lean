import Migration.QuarterLaurentPaths

/-! The univariate comparison polynomial retains only static frequencies
through 500. All discarded terms enter the error in the joint Wiener norm. -/

noncomputable section
open Set
namespace MigrationGeometry.RestartDuhamel.Laurent
open PrimitiveBounds

def peakBound (p : Series) (B : ℝ) : Prop :=
  ∀ k ∈ p.support, peak p k.2 ≤ B

theorem peak_all {p : Series} {B : ℝ} (cap : peakBound p B) (hb : 0≤B) :
    ∀ n, peak p n ≤ B := by
  intro n
  by_cases ex : ∃ k ∈ p.support, k.2 = n
  · obtain ⟨k,hk,rfl⟩ := ex
    exact cap _ hk
  · have z : peak p n = 0 := by
      unfold peak Finsupp.sum
      apply Finset.sum_eq_zero
      intro k hk
      exact if_neg (fun e => ex ⟨k,hk,e.symm⟩)
    exact z.le.trans hb

def roundCoord (x : ℝ) : ℝ :=
  if x < 0 then -(⌊4096*(-x)+1/2⌋:ℝ)/4096 else (⌊4096*x+1/2⌋:ℝ)/4096

def clipped (p : Series) : Series :=
  p.sum fun k z => if k.1=0 ∧ |k.2| ≤ 500 then
    Finsupp.single k ⟨roundCoord z.re,roundCoord z.im⟩ else 0

def staticPart (p : Series) : Series :=
  p.sum fun k z => if k.1=0 then Finsupp.single k z else 0

theorem clipped_box (p : Series) : Box 0 500 (clipped p) := by
  unfold clipped Finsupp.sum
  apply Box.sum
  intro k _
  dsimp only
  split
  · rename_i e
    exact Box.single (by rw [e.1]; simp) e.2 _
  · exact Box.zero

theorem clipped_static (p : Series) : Static (convolve (clipped p) (clipped p)) := by
  intro k hk
  have b := ((clipped_box p).product (clipped_box p) k hk).1
  simpa using b

theorem staticPart_static (p : Series) : Static (staticPart p) := by
  intro k hk
  by_contra e
  apply Finsupp.mem_support_iff.mp hk
  unfold staticPart Finsupp.sum
  rw [Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro l _
  dsimp only
  by_cases a : l.1=0
  · have n : l ≠ k := by rintro rfl; contradiction
    simp [a,n]
  · simp [a]

end MigrationGeometry.RestartDuhamel.Laurent

namespace MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000
open MigrationGeometry.RestartDuhamel Laurent PrimitiveBounds

def shortSlope : Series := clipped slopeSeries
def shortSquare : Series := convolve shortSlope shortSlope
def fixedSecond : Series := staticPart secondSeries

/-- Every entry refers exclusively to finite sums over the archived data
or to the single static square. -/
structure MomentTable : Prop where
  slope : mass slopeSeries ≤ 965
  second : mass secondSeries ≤ 185000
  third : mass (dx secondSeries) ≤ 54000000
  fourth : mass fourthSeries ≤ 19000000000
  slopePeak : peakBound slopeSeries 15
  fourthPeak : peakBound fourthSeries 110000000
  fixedEnergy : squareMass fixedSecond ≤ 52000000
  secondTail : mass (secondSeries-fixedSecond) ≤ 450
  slopeGap : mass (slopeSeries-shortSlope) ≤ 13/10
  short : mass shortSlope ≤ 965
  shortPeak : peakBound shortSlope 15
  square : mass shortSquare ≤ 268000
  squareEnergy : squareMass shortSquare ≤ 83000000

def quarterPhase (i : ℕ) : PathPhase duration :=
  ⟨fun t => timePhase ((i:ℝ)*duration+t.val),
    phase_continuous.comp (continuous_const.add continuous_subtype_val)⟩

theorem slope_path (i : ℕ) :
    Field.tangentRate (archivePath i) = path (quarterPhase i) slopeSeries := by
  apply ext_field
  intro t x
  rw [path_value]
  have d := Field.first_angle_deriv (archivePath i) t x
  rw [←archive_reconstruction i t] at d
  have e : archive ((i:ℝ)*duration+t.val) =
      fun s => value archiveSeries ((quarterPhase i) t) s + (Real.pi:ℂ) :=
    (funext (value_archiveSeries _)).symm
  rw [e] at d
  exact d.unique ((value_dx _ _ x).add_const _)

theorem second_path (i : ℕ) :
    Field.secondRate (archivePath i) = path (quarterPhase i) secondSeries := by
  apply ext_field
  intro t x
  have d := Field.second_angle_deriv (archivePath i) t x
  rw [slope_path] at d
  exact d.unique (path_dx _ _ t x)

end MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.second_path
#print axioms MigrationGeometry.RestartDuhamel.Laurent.clipped_static
