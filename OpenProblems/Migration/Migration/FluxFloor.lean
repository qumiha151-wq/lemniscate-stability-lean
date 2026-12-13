import Migration.ScalarCap
import Migration.ScalarTest

noncomputable section
open Set
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece
set_option backward.isDefEq.respectTransparency false

namespace Cubic

def troughNumerator (u : Cubic) : ℤ := min (min u.a u.b) (min u.c u.d)

def trough (u : Cubic) : ℝ := (u.troughNumerator:ℝ)/1000000000000

def baseRadius (u : Cubic) : ℝ := 8*(1+(u.trough-1/100)/4)^4

theorem lower_trough (u : Cubic) : u.lower u.troughNumerator = true := by
  have left : u.troughNumerator ≤ min u.a u.b := min_le_left _ _
  have right : u.troughNumerator ≤ min u.c u.d := min_le_right _ _
  obtain ⟨ha,hb⟩ := le_min_iff.mp left
  obtain ⟨hc,hd⟩ := le_min_iff.mp right
  exact decide_eq_true ⟨ha,hb,hc,hd⟩

private theorem trough_bound (u : Cubic) (hu : u.lower (-1000000000) = true) :
    -1/1000 ≤ u.trough := by
  unfold lower at hu
  obtain ⟨ha,hb,hc,hd⟩ := of_decide_eq_true hu
  have hn : -1000000000 ≤ u.troughNumerator := le_min (le_min ha hb) (le_min hc hd)
  have ht : (-1000000000:ℝ) ≤ u.troughNumerator := by exact_mod_cast hn
  unfold trough
  linarith only [ht]

end Cubic

theorem Twin.row_trough {j : ℕ} (hj : j ≤ 453) :
    -1/1000 ≤ (Twin.row j).E.trough :=
  Cubic.trough_bound _ (Twin.valid hj).1

/-- Apply the exponential tangent bound at one fourth of the log scale.
The lower bound on the controls keeps its fourth power order preserving. -/
theorem baseRadius_le (u : Cubic) {x : ℝ} (hu : -1/1000 ≤ u.trough)
    (hx : u.trough - 1/100 ≤ x) : u.baseRadius ≤ 8*Real.exp x := by
  have pos : 0 ≤ 1 + (u.trough-1/100)/4 := by linarith only [hu]
  have h : 1 + (u.trough-1/100)/4 ≤ Real.exp (x/4) :=
    le_trans (by linarith only [hx]) (Real.add_one_le_exp (x/4))
  have four := pow_le_pow_left₀ pos h 4
  rw [← Real.exp_nat_mul,show ((4:ℕ):ℝ)*(x/4) = x by push_cast; ring] at four
  exact mul_le_mul_of_nonneg_left four (by norm_num)

theorem AllPass.localLower {F : ℕ → AngularPiece} (h : AllPass F) {j : ℕ} (hj : j ≤ 453)
    {s : ℝ} (hs : s ∈ Icc 0 (F j).S) :
    (Twin.row j).E.baseRadius ≤ (F j).radius (right F 453 j) s := by
  apply baseRadius_le _ (Twin.row_trough hj)
  have b : (Twin.row j).E.trough ≤ (F j).pull (Twin.row j).E s :=
    (F j).pull_bound _ (Twin.row j).E.lower_trough hs
  linarith only [b,(abs_le.mp (h.log_estimate hj hs)).1]

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Cubic.lower_trough
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Twin.row_trough
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.baseRadius_le
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.AllPass.localLower
