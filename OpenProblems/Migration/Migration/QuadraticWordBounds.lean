import Migration.QuadraticWordCost
import Migration.QuarterQuadratic

/-! Translate the integer scans into support and mass bounds for the
actual Laurent arrays. The factors account for the two signed modes. -/

noncomputable section
namespace MigrationGeometry.NormalJacobi.Rounding.Input.QuadraticWords
open MigrationGeometry.RestartDuhamel Laurent
open MigrationGeometry.NormalJacobi.Rounding.Input.KernelMoments
set_option maxHeartbeats 1000000

def amplitude (bits : ℕ) : Raw → ℂ := laneValue squareLane (2^bits)
def arrayAt (bits : ℕ) (l : List Raw) : Series := row (amplitude bits) l

private theorem pair_box {j : ℤ} {n hi : ℕ} (h : |j| ≤ 10) (b : n≤hi) (z : ℂ) :
    Box 10 hi (pair j n z) := by
  have t : |(n:ℤ)| ≤ hi := by simpa using b
  exact (Box.single h t _).add (Box.single h (by rw [abs_neg]; exact t) _)

private theorem cell_box {a : Raw} {hi : ℕ} (h : a.time≤10) (b : a.space≤hi) (z : ℂ) :
    Box 10 hi (cell a z) := by
  have t : |(a.time:ℤ)| ≤ 10 := by simp; omega
  unfold cell
  split
  · exact pair_box (by norm_num) b _
  · exact (pair_box t b _).add (pair_box (by rw [abs_neg]; exact t) b _)

private theorem row_box {lo hi : ℕ} {l : List Raw}
    (h : ∀a∈l, a.time≤10 ∧ lo≤a.space ∧ a.space≤hi) (f : Raw → ℂ) :
    Box 10 hi (row f l) := by
  induction l with
  | nil => exact Box.zero
  | cons a l ih =>
    obtain ⟨v,w⟩ := List.forall_mem_cons.mp h
    exact (cell_box v.1 v.2.2 _).add (ih w)

theorem Checked.box {lo hi fee : ℕ} {l : List Raw} (h : Checked lo hi fee l) (bits : ℕ) :
    Box 10 hi (arrayAt bits l) := row_box h.range _

theorem Checked.zero {hi fee : ℕ} {l : List Raw} (h : Checked 1 hi fee l) (bits : ℕ) (j : ℤ) :
    arrayAt bits l (j,0)=0 := by
  apply Finsupp.notMem_support_iff.mp
  intro e
  obtain ⟨a,ha,k⟩ := row_support (f:=amplitude bits) (l:=l) e
  have b := (h.range a ha).2.1
  simp at k
  omega

private theorem array_cost (bits : ℕ) (l : List Raw) :
    mass (arrayAt bits l) ≤ (squareCost l:ℝ)/2^bits := by
  unfold arrayAt
  induction l with
  | nil => simp [mass,row,squareCost]
  | cons a l ih =>
    have h : squareCost (a::l)=cost2 a.re a.im+squareCost l := rfl
    rw [row_cons,h,Nat.cast_add,add_div]
    apply (mass_add ..).trans
    refine add_le_add ((cell_mass ..).trans ?_) ih
    rw [amplitude,laneValue,norm_div,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (by positivity),←mul_div_assoc]
    exact div_le_div_of_nonneg_right (gauss_bound ..) (by positivity)

theorem Checked.bound {lo hi fee : ℕ} {l : List Raw} (h : Checked lo hi fee l) (bits : ℕ) :
    mass (arrayAt bits l) ≤ (fee:ℝ)/2^bits := by
  rw [←h.cost]
  exact array_cost _ _

end MigrationGeometry.NormalJacobi.Rounding.Input.QuadraticWords
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.QuadraticWords.Checked.bound
