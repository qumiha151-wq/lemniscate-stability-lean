import Migration.LabelGeometry

/-! Transfer the integer comparisons for the half-slab data to real inequalities.
This module does not assert that the supplied numbers enclose a geometric solution. -/

noncomputable section
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.LabelTable

def guard : ℝ := 1000001 / 1000000

/-- Raw lower radius, first reference cap and root, each as a fraction. -/
structure Row where
  loNum : ℕ
  loDen : ℕ
  refNum : ℕ
  refDen : ℕ
  rootNum : ℕ
  rootDen : ℕ

namespace Row

def low (q : Row) : ℝ := q.loNum / (q.loDen : ℝ)
def refCap (q : Row) : ℝ := q.refNum / (q.refDen : ℝ)
def root (q : Row) : ℝ := q.rootNum / (q.rootDen : ℝ)

/-- Clear the real denominators before checking the two inequalities. -/
def valid (q : Row) : Bool := decide (
    0 < q.loDen ∧ 0 < q.refDen ∧ 0 < q.rootDen ∧
    15 * q.loDen * 1000001 ≤ 2 * q.loNum * 1000000 ∧
    (1000001 * 10000 * q.refNum + q.refDen) * q.rootNum ≤
      370 * 10000000000 * q.refDen * q.rootDen)

theorem bounds (q : Row) (h : q.valid = true) :
    15 / 2 ≤ q.low / guard ∧
    (guard * q.refCap + 1 / 10^10) * q.root ≤ 370 := by
  unfold valid at h
  obtain ⟨h₁,h₂,h₃,lo,hi⟩ := of_decide_eq_true h
  have d₁ : 0 < (q.loDen : ℝ) := by exact_mod_cast h₁
  have d₂ : 0 < (q.refDen : ℝ) := by exact_mod_cast h₂
  have d₃ : 0 < (q.rootDen : ℝ) := by exact_mod_cast h₃
  constructor
  · have hl : 15 * (q.loDen : ℝ) * 1000001 ≤ 2 * q.loNum * 1000000 := by
      exact_mod_cast lo
    unfold low guard
    field_simp
    linarith only [hl]
  · have hu : (1000001 * 10000 * (q.refNum : ℝ) + q.refDen) * q.rootNum ≤
        370 * 10000000000 * q.refDen * q.rootDen := by exact_mod_cast hi
    unfold guard refCap root
    field_simp
    linarith only [hu]

end Row

def highValid (n d : ℕ) : Bool := decide (0 < d ∧ 2 * n * 1000001 ≤ 19 * d * 1000000)

theorem high_bound (n d : ℕ) (h : highValid n d = true) :
    n / (d : ℝ) * guard ≤ 19 / 2 := by
  unfold highValid at h
  obtain ⟨hd,le⟩ := of_decide_eq_true h
  have pd : 0 < (d : ℝ) := by exact_mod_cast hd
  have hh : 2 * (n : ℝ) * 1000001 ≤ 19 * d * 1000000 := by exact_mod_cast le
  unfold guard
  field_simp
  linarith only [hh]

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.LabelTable
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.LabelTable.Row.bounds
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.LabelTable.high_bound
