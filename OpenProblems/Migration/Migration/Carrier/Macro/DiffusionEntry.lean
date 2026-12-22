import Migration.Carrier.Macro.MajorantProduct

/-! # One scalar transport entry in either direction and its time estimates -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Macro

open Frequency Evolution
variable {a b d : ℝ}

theorem direct (l : a ≤ b) : Clock a b a b 1 := ⟨l,fun t h => by simpa using h⟩

namespace Law
variable (D : Law a b d) (l : a ≤ b)

def kernel (j : Slot) (n : ℤ) := D.rate.entry (direct l) (speed j) (n-j.2)
def drag (j : Slot) (n : ℤ) := D.rate.productEntry (direct l) (speed j) (n-j.2)

theorem kernel_bounds (k : ℕ) :
    ∃ M, Majorant k M ∧ ∀ j n,
      TimeBounds d (speed j) a b (M (n-j.2)) (D.kernel l j n) ∧
      TimeBounds d (speed j) a b (M (n-j.2)) (D.drag l j n) := by
  obtain ⟨M,s,p⟩ := D.rate.common k
  exact ⟨M,s,fun j n => p (direct l) (speed j) (n-j.2)⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  (S : Scale a b E)

theorem two_orders {M : ℝ} {j : Slot} {T : Data a b →L[ℂ] Paths a b}
    (p : 0 < d) (h : TimeBounds d (speed j) a b M T) (x : E) :
    size j^2 * ‖S.out (T (S.into x))‖ ≤ (2/d*M)*‖x‖ := by
  apply (mul_le_mul_of_nonneg_right (mag_square j) (norm_nonneg _)).trans
  have u := mul_le_mul_of_nonneg_left (S.bound h x) (show 0 ≤ 2/d by positivity)
  convert u using 1 <;> field_simp

end Law

end Macro

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Macro.Law.kernel_bounds
#print axioms MigrationGeometry.Carrier.Macro.Law.two_orders
