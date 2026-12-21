import Migration.Carrier.Frequency.LocalizationGain

/-! # Reduce radial sums to two ordinary integer translates with a uniform constant -/

noncomputable section
open Set Filter Real
open scoped Topology
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Frequency
variable {ξ μ : ℝ} {m n : ℤ}

def shell (n m : ℤ) := wt (|n|-|m|)
def center (μ : ℝ) : ℤ := ⌊radius μ⌋

theorem shell_one (n m : ℤ) : 1 ≤ shell n m := wt_one _
theorem shell_pos (n m : ℤ) : 0 < shell n m := wt_pos _

theorem shell_real (n m : ℤ) : shell n m = 1 + abs (|(n:ℝ)| - |(m:ℝ)|) := by
  simp [shell,wt]

theorem shell_le (h : |ξ| ≤ 1) (μ : ℝ) (n : ℤ) :
    shell n (center μ) ≤ 3 * gap ξ μ n := by
  have j := Int.floor_le (radius μ)
  have p := Int.lt_floor_add_one (radius μ)
  have m : 0 ≤ (⌊radius μ⌋:ℤ) := Int.floor_nonneg.mpr (radius_nn _)
  have f : abs (|(n:ℝ)| - freq ξ n) ≤ 1 := by
    apply le_trans (abs_abs_sub_abs_le_abs_sub _ _)
    simpa using h
  rw [shell_real,center,abs_of_nonneg (show (0:ℝ) ≤ (⌊radius μ⌋:ℤ) by exact_mod_cast m)]
  have u := abs_le.mp f
  have v := abs_le.mp (le_refl |freq ξ n - radius μ|)
  have y := abs_nonneg (freq ξ n-radius μ)
  unfold gap
  rw [← le_sub_iff_add_le',abs_le]
  constructor <;> linarith

theorem wt_eig (h : |ξ| ≤ 1) (μ : ℝ) (n : ℤ) :
    wt n ≤ 2 * gap ξ μ n * eig μ ∧ eig μ ≤ 2 * gap ξ μ n * wt n := by
  have f : abs (|(n:ℝ)| - freq ξ n) ≤ 1 := by
    apply le_trans (abs_abs_sub_abs_le_abs_sub _ _)
    simpa using h
  have u := abs_le.mp f
  have v := abs_le.mp (le_refl |freq ξ n - radius μ|)
  have y := abs_nonneg (freq ξ n-radius μ)
  have l := radius_nn μ
  have z := abs_nonneg (n:ℝ)
  unfold wt gap eig
  constructor <;> nlinarith only [u.1,u.2,v.1,v.2,y,z,l,mul_nonneg y z,mul_nonneg y l]

theorem shell_pair (h : |ξ| ≤ 1) (μ : ℝ) (n m : ℤ) :
    shell n m ≤ 6 * max (gap ξ μ n) (gap ξ μ m) := by
  have f : shell n m ≤ shell n (center μ) + shell m (center μ) := by
    simp only [shell_real]
    have a := abs_sub_le |(n:ℝ)| |(center μ:ℝ)| |(m:ℝ)|
    rw [abs_sub_comm |(center μ:ℝ)|] at a
    linarith
  linarith [shell_le h μ n,shell_le h μ m,le_max_left (gap ξ μ n) (gap ξ μ m),
    le_max_right (gap ξ μ n) (gap ξ μ m)]

end Frequency

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Frequency.shell_le
#print axioms MigrationGeometry.Carrier.Frequency.wt_eig
#print axioms MigrationGeometry.Carrier.Frequency.shell_pair
