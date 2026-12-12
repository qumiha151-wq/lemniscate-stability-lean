import Migration.QuarterKernelMoments

/-! All three quadratic tests fit in the same finite coefficient box. -/

noncomputable section
namespace MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000
open MigrationGeometry.RestartDuhamel Laurent
open MigrationGeometry.NormalJacobi.Rounding.Input.EarlySquare.Slab000
set_option maxHeartbeats 800000

private theorem h_box (n : ℕ) : Box n 0 (harmonic n) := by
  unfold harmonic
  exact (Box.single (by simp) (by simp) _).add (Box.single (by simp) (by simp) _)

theorem clock_rate_box (n : ℕ) : Box n 0 (rateHarmonic n) := by
  induction n using Nat.twoStepInduction with
  | zero => exact Box.zero
  | one => exact Box.single (by simp) (by simp) _
  | more n a b =>
    rw [rateHarmonic]
    apply Box.sub
    · apply Box.add
      · exact ((h_box (n+1)).twist_closed _).mono (by omega) le_rfl
      · exact (((h_box 1).product b).twist_closed _).mono (by omega) (by omega)
    · exact a.mono (by omega) le_rfl

private theorem space_box {a : Raw} (h : a.space≤3697) : Box 0 3697 (spatialPair a) := by
  have r : |(a.space:ℤ)| ≤ 3697 := by simp; omega
  unfold spatialPair
  split
  · exact Box.single (by simp) (by norm_num) _
  · exact (Box.single (by simp) r _).add (Box.single (by simp) (by rw [abs_neg]; exact r) _)

private theorem rates_box (l : List Raw) (h : ∀ a∈l, a.time≤10 ∧ a.space≤3697) :
    Box 10 3697 (l.map fun a => convolve (rateHarmonic a.time) (spatialPair a)).sum := by
  induction l with
  | nil => exact Box.zero
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.forall_mem_cons.mp h
    exact (((clock_rate_box a.time).product (space_box ha.2)).mono (by omega) (by omega)).add
      (ih hl)

private theorem joint_rates_box (l : List Raw) (h : ∀ a∈l, a.time≤10 ∧ a.space≤3697) :
    Box 10 3697 (joint rateHarmonic l (2^57)) :=
  (rates_box l h).twist_closed _

theorem archive_rate_box : Box 10 3697 archiveRateSeries := by
  unfold archiveRateSeries
  apply joint_rates_box
  simpa only [List.all_eq_true,decide_eq_true_eq] using angle_box

def stressAt (u : Series) : Series :=
  convolve secondSeries secondSeries - scale (1/2) (convolve u u)

def forcingAt (u q : Series) : Series :=
  convolve slopeSeries q - scale (5/2) (convolve u secondSeries)
    - fourthSeries - archiveRateSeries

structure QuadraticTest (u q m r : Series) : Prop where
  uBox : Box 10 5400 u
  qBox : Box 10 5400 q
  mBox : Box 10 0 m
  rBox : Box 10 5400 r
  qZero : ∀ j : ℤ, q (j,0)=0
  first : squareMass (squareSeries-u) ≤ 1/10^24
  second : squareMass (stressAt u-m-dx q) ≤ 1/10^12
  third : squareMass (forcingAt u q-r) ≤ 1/10^6
  residual : mass r ≤ 42

namespace QuadraticTest
variable {u q m r : Series}

theorem first_box (h : QuadraticTest u q m r) : Box 20 10800 (squareSeries-u) := by
  have v : Box 10 3697 slopeSeries := archive_box.twist_closed _
  exact ((v.product v).mono (by norm_num) (by norm_num)).sub
    (h.uBox.mono (by norm_num) (by norm_num))

theorem second_box (h : QuadraticTest u q m r) :
    Box 20 10800 (stressAt u-m-dx q) := by
  have v : Box 10 3697 slopeSeries := archive_box.twist_closed _
  have w : Box 10 3697 secondSeries := v.twist_closed _
  exact ((((w.product w).mono (by norm_num) (by norm_num)).sub
    ((h.uBox.product h.uBox).twist_closed _)).sub
    (h.mBox.mono (by norm_num) (by norm_num))).sub
      ((h.qBox.twist_closed _).mono (by norm_num) (by norm_num))

theorem third_box (h : QuadraticTest u q m r) :
    Box 20 10800 (forcingAt u q-r) := by
  have v : Box 10 3697 slopeSeries := archive_box.twist_closed _
  have w : Box 10 3697 secondSeries := v.twist_closed _
  have f : Box 10 3697 fourthSeries := (w.twist_closed _).twist_closed _
  exact (((((v.product h.qBox).mono (by norm_num) (by norm_num)).sub
    (((h.uBox.product w).twist_closed _).mono (by norm_num) (by norm_num))).sub
    (f.mono (by norm_num) (by norm_num))).sub
    (archive_rate_box.mono (by norm_num) (by norm_num))).sub
    (h.rBox.mono (by norm_num) (by norm_num))

end QuadraticTest
end MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.QuadraticTest.third_box
