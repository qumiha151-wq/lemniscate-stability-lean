import SolitonClassification.Limits.CurvePeriods

/-! # A reduced rational turn gives the first closed period, even for immersed curves -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Branch
open Phased

namespace ArcData
variable (r : ArcData)

theorem turn_divides {j n : ℕ} {m : ℤ} (a : j*r.turn=m*(2*π))
    (i : IsCoprime (j:ℤ) m) (k : spin (n*r.turn)=1) : j∣n := by
  obtain ⟨b,l⟩ := spin_integral.mp k
  have e : (m:ℝ)*n=(j:ℝ)*b := by
    apply mul_right_cancel₀ (show (2*π:ℝ)≠0 by positivity)
    linear_combination (j:ℝ)*l-(n:ℝ)*a
  apply Int.natCast_dvd_natCast.mp
  apply i.dvd_of_dvd_mul_left
  exact ⟨b,by exact_mod_cast e⟩

theorem least_closed {j : ℕ} {m : ℤ} (a : j*r.turn=m*(2*π))
    (i : IsCoprime (j:ℤ) m) :
    Function.Periodic r.curve (j*r.length) ∧
    ∀ x : ℝ, 0<x → Function.Periodic r.curve x → j*r.length≤x := by
  refine ⟨(r.rotates (spin_integral.mpr ⟨m,a⟩)).1,fun x b p => ?_⟩
  obtain ⟨n,k,e,h⟩ := (r.closed_period_iff b).mp p
  rw [e]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_of_dvd k (r.turn_divides a i h))
    r.length_pos.le

end ArcData

end Branch

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Branch.ArcData.least_closed
