import Migration.ScalarTable

noncomputable section
open Set
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

namespace Cubic

def peakNumerator (u : Cubic) : ℤ := max (max u.a u.b) (max u.c u.d)

def peak (u : Cubic) : ℝ := (u.peakNumerator:ℝ)/1000000000000

def cap (u : Cubic) : ℝ := 8 / (1 - (u.peak+1/100)/4)^4

/-- The Bernstein basis preserves the upper bound on the four controls. -/
theorem eval_le_peak (u : Cubic) {x : ℝ} (hx : x ∈ Icc 0 1) : u.eval x ≤ u.peak := by
  have hl : max u.a u.b ≤ u.peakNumerator := le_max_left _ _
  have hr : max u.c u.d ≤ u.peakNumerator := le_max_right _ _
  obtain ⟨ha,hb⟩ := max_le_iff.mp hl
  obtain ⟨hc,hd⟩ := max_le_iff.mp hr
  have h : 0 ≤ x := hx.1
  have k : 0 ≤ 1-x := sub_nonneg.mpr hx.2
  unfold eval peak
  apply div_le_div_of_nonneg_right _ (by norm_num)
  linarith only [
    mul_le_mul_of_nonneg_right (show (u.a:ℝ) ≤ u.peakNumerator by exact_mod_cast ha)
      (pow_nonneg k 3),
    mul_le_mul_of_nonneg_right (show (u.b:ℝ) ≤ u.peakNumerator by exact_mod_cast hb)
      (mul_nonneg h (sq_nonneg (1-x))),
    mul_le_mul_of_nonneg_right (show (u.c:ℝ) ≤ u.peakNumerator by exact_mod_cast hc)
      (mul_nonneg (sq_nonneg x) k),
    mul_le_mul_of_nonneg_right (show (u.d:ℝ) ≤ u.peakNumerator by exact_mod_cast hd)
      (pow_nonneg h 3)]

end Cubic

theorem pull_le_peak (p : AngularPiece) (u : Cubic) {s : ℝ} (hs : s ∈ Icc 0 p.S) :
    p.pull u s ≤ u.peak :=
  u.eval_le_peak ⟨sub_nonneg.mpr ((div_le_one p.size).mpr hs.2),
    sub_le_self _ (div_nonneg hs.1 p.size.le)⟩

namespace Twin

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private def accepted (v : Twin) : Bool := decide (v.E.peakNumerator ≤ 540000000000)

theorem caps_checked : rows.all accepted = true := by decide +kernel

private theorem accepted_line {L : List Twin} (h : L.all accepted = true)
    {i : ℕ} (hi : i < L.length) : accepted (line L i) = true := by
  induction i generalizing L with
  | zero =>
    cases L with
    | nil => simp at hi
    | cons x xs => exact (Bool.and_eq_true_iff.mp h).1
  | succ i ih =>
    cases L with
    | nil => simp at hi
    | cons x xs => exact ih (Bool.and_eq_true_iff.mp h).2 (Nat.lt_of_succ_lt_succ hi)

private theorem accepted_peak {v : Twin} (h : accepted v = true) : v.E.peak ≤ 54/100 := by
  have hn : v.E.peakNumerator ≤ 540000000000 := of_decide_eq_true h
  have ha : (v.E.peakNumerator:ℝ) ≤ 540000000000 := by exact_mod_cast hn
  unfold Cubic.peak
  linarith only [ha]

theorem row_peak {i : ℕ} (hi : i ≤ 453) : (row i).E.peak ≤ 54/100 :=
  accepted_peak (accepted_line caps_checked (by rw [count]; omega : i < rows.length))

end Twin

/-- A rational radius bound, with 0.01 reserved for the log-scale error. -/
theorem radius_le_cap (u : Cubic) {x : ℝ} (hu : u.peak ≤ 54/100)
    (hx : x ≤ u.peak + 1/100) : 8*Real.exp x ≤ u.cap := by
  have pos : 0 < 1 - (u.peak+1/100)/4 := by linarith only [hu]
  have h : 1 - (u.peak+1/100)/4 ≤ Real.exp (-x/4) :=
    le_trans (by linarith only [hx]) (Real.add_one_le_exp (-x/4))
  have four := pow_le_pow_left₀ pos.le h 4
  rw [← Real.exp_nat_mul,show ((4:ℕ):ℝ)*(-x/4) = -x by push_cast; ring] at four
  rw [Cubic.cap,le_div_iff₀ (pow_pos pos 4)]
  calc
    _ ≤ 8*Real.exp x * Real.exp (-x) := mul_le_mul_of_nonneg_left four (by positivity)
    _ = 8 := by rw [mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Cubic.eval_le_peak
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.pull_le_peak
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Twin.caps_checked
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Twin.row_peak
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.radius_le_cap
