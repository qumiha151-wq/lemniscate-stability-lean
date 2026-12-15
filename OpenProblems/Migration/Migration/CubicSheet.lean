import Migration.CubicLinks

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

open Twin
variable {a : Archive} {b : ℕ → Account} {q w : ℕ → ℝ} {small : a.Small}
  {i : ℕ} {s : ℝ}

def meshBill (i : ℕ) := 1005/1000 * LabelRate.h (453-i) * (referenceRoot i)^4

/-- Rational comparisons only. None of the older bounds on the first
three derivatives of the reference enter these scalar tests. -/
structure Sheet (b : ℕ → Account) (q w : ℕ → ℝ) : Prop where
  linked : Linked b
  pos : ∀ i ≤ 453, 0 < (b i).A
  tiny : ∀ i ≤ 453, 0 ≤ (b i).G ∧ (b i).G ≤ 1/10^18
  balance : ∀ i ≤ 453, (b i).outgoing i ≤ (row i).E.baseRadius * (b i).G
  limit : ∀ i ≤ 453, 0 ≤ q i ∧ q i ≤ 5/4*Panel.load (453-i)
  fee : ∀ i ≤ 453, cubicPayment (b i) (LabelRate.h (453-i)) (referenceRoot i) i ≤ (q i)^2
  start : w 454 = 0
  step : ∀ i ≤ 453, (2+meshBill i)*(q i+w (i+1)) ≤ (2-meshBill i)*w i
  total : ∀ i ≤ 453, (referenceRoot i)^2*w i ≤ 1/10^6

theorem Sheet.light (z : Sheet b q w) (hi : i ≤ 453) : (b i).G ≤ 1/100 :=
  (z.tiny i hi).2.trans (by norm_num)

theorem Sheet.ceiling (z : Sheet b q w) (hi : i ≤ 453) :
    cubicPayment (b i) (LabelRate.h (453-i)) (referenceRoot i) i ≤
      (5/4)^2*Panel.load (453-i)^2 := by
  obtain ⟨p,t⟩ := z.limit i hi
  rw [← mul_pow]
  exact (z.fee _ hi).trans (pow_le_pow_left₀ p t _)

theorem Sheet.accumulate (z : Sheet b q w) (a : Archive) (small : a.Small) :
    Panel.Accumulation (a.P small) referenceRoot q w := by
  refine ⟨z.start,?_,z.total⟩
  intro i hi
  have width : (a.P small i).S = LabelRate.h (453-i) := a.widths small i hi
  unfold Panel.bill
  rw [width]
  exact z.step i hi

/-- The sole additional angular load test is a single nonnegative
quadratic moment. All other bounds on the angle are shared with
the shape argument. -/
def MomentsOK (a : Archive) (b : ℕ → Account) : Prop :=
  ∀ i ≤ 453, moment (loadS (LabelRate.h (453-i)) (a.encoded i)) ≤ (b i).A^2

theorem encoded_panel (a : Archive) (small : a.Small) (hi : i ≤ 453) (v x : ℝ) :
    (a.pieces small i).f v x =
      realVal (a.encoded i) (1-2*v/(a.pieces small i).S) x + Real.pi := by
  rw [a.angles small i hi,a.widths small i hi]
  exact a.encoded_eq hi v x

theorem MomentsOK.integral (m : a.MomentsOK b) (small : a.Small) (hi : i ≤ 453) :
    let p := a.pieces small i
    p.S * (∫ s in (0:ℝ)..p.S, p.defectSize s ^ 2) ≤ (b i).A^2 := by
  have e := m i hi
  rw [← a.widths small i hi] at e
  exact (defect_moment (a.encoded_panel small hi)).trans_le e

end Archive

end MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Archive.Sheet.ceiling
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Archive.Sheet.accumulate
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Archive.MomentsOK.integral
