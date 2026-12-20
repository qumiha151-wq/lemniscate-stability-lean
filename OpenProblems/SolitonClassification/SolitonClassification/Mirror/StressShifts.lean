import SolitonClassification.Mirror.RotationEscape

/-! # Every curvature period produces a rational shift fixing all stress samples -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Mirror
open Reflection SlowStress

variable (p : Journey)

theorem phase_ratio {r : ℕ} {b : ℝ} (h : Advances p.phaseAt b (r*cycle)) (s : ℝ) :
    p.parameter (s+b)=p.parameter s+2*r/p.j := by
  have i : (p.j:ℝ)≠0 := by exact_mod_cast p.count.ne'
  have q := h s
  rw [Journey.phaseAt,Journey.phaseAt] at q
  apply mul_left_cancel₀ p.phase_pos.ne'
  rw [q,mul_add,add_right_inj,phase]
  field_simp

theorem fixed_samples {b : ℝ} (i : 0<b) (k : Function.Periodic p.k b) :
    ∃ r : ℕ, 0<r ∧ Advances p.phaseAt b (r*cycle) ∧
      ∀ m : ℕ, p.arc.w (m*(2*r/p.j))=1 := by
  obtain ⟨r,d,e⟩ := phase_return p i k
  refine ⟨r,d,e,fun m => ?_⟩
  have z := (p.k_period_w k).nat_mul m 0
  rw [Function.comp_apply,Function.comp_apply,repeat_angle (phase_ratio p e) m,
    p.parameter_zero,zero_add,p.w_zero] at z
  exact z

theorem forced_divisor {n r : ℕ} (h : Nat.Coprime n p.j) {q : ℤ}
    (v : (n:ℝ)*(2*r/p.j)=q*2) : p.j∣r := by
  have j := p.count
  have u : (n:ℝ)*r=p.j*q := by
    field_simp at v
    linarith
  apply Int.natCast_dvd_natCast.mp
  apply h.symm.isCoprime.dvd_of_dvd_mul_left
  exact ⟨q,by exact_mod_cast u⟩

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.fixed_samples
#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.forced_divisor
