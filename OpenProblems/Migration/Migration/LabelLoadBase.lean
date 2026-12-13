import Migration.LabelBlocks

noncomputable section
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
open PhysicalModes
set_option maxHeartbeats 800000

/-- The original row number is subtracted from 453 before looking up
the budget, so no reversal of the numerical data is required. -/
def loadTest (n i : ℕ) : Bool :=
  let j := 453 - i
  decide ((251 * n * 10^10 * 2^(levels j))^2 ≤ (100 * 2^160 * units j)^2)

def loadCheck (l : List ℕ) : ℕ → Bool :=
  l.foldr (fun n tail i => loadTest n i && tail (i+1)) (fun _ => true)

theorem loadCheck_read {l : List ℕ} {i : ℕ} (h : loadCheck l i = true) (x : ℕ)
    (hx : x < l.length) : loadTest (l[x]?.getD 0) (i+x) = true := by
  induction l generalizing i x with
  | nil => simp at hx
  | cons n l ih =>
    rw [loadCheck, List.foldr_cons] at h
    obtain ⟨h₀,h₁⟩ := Bool.and_eq_true_iff.mp h
    cases x with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.getD_some, Nat.add_zero]
      exact h₀
    | succ x =>
      rw [List.getElem?_cons_succ, show i + x.succ = i+1+x from by omega]
      exact ih h₁ x (Nat.lt_of_succ_lt_succ hx)

theorem load_transfer (q j : ℕ)
    (h : (251 * q * 10^10 * 2^(levels j))^2 ≤ (100 * 2^160 * units j)^2) :
    (251/100 * ((q:ℝ) / 2^160))^2 ≤ (cost j / 2^(levels j))^2 := by
  have m : (251 * (q:ℝ) * 10^10 * 2^(levels j))^2 ≤
      (100 * 2^160 * (units j : ℝ))^2 := by exact_mod_cast h
  unfold cost
  field_simp
  simpa only [mul_pow, ← pow_mul] using m

theorem loadCheck_sq {l : List ℕ} (len : l.length = 454) (h : loadCheck l 0 = true)
    {j : ℕ} (hj : j < 454) :
    (251/100 * ((l[453-j]?.getD 0 : ℝ) / 2^160))^2 ≤ (cost j / 2^(levels j))^2 := by
  have hi : 453-j < l.length := by rw [len]; omega
  have t := loadCheck_read h _ hi
  unfold loadTest at t
  rw [show 453 - (0+(453-j)) = j by omega] at t
  exact load_transfer _ _ (of_decide_eq_true t)

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.loadCheck_sq

