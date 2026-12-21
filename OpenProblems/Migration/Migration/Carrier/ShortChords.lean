import Migration.Carrier.LongChords

/-! # Freezing the slow tangent introduces only the modulus on a shrinking interval -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

namespace Chord
variable {X Y Z : ℝ → ℂ} {n C ε D δ z m h : ℝ}

theorem frozen_error (v : Fit Y Z X n C ε)
    (a : ∀ s, ∀ u ∈ Icc 0 δ, ‖Z (s+u) - Z s‖ < ε)
    (b : D ≤ δ*n) (s x : ℝ) (u : x ∈ Icc s (s+D)) :
    ‖deriv X x - Z (s/n)*T x‖ ≤ 2*ε := by
  have j := a (s/n) ((x-s)/n) ⟨div_nonneg (sub_nonneg.mpr u.1) v.pos.le,
    (div_le_iff₀ v.pos).mpr (by linarith [u.2])⟩
  rw [← add_div,add_sub_cancel] at j
  have e := norm_sub_le_norm_sub_add_norm_sub (deriv X x) (Z (x/n)*T x) (Z (s/n)*T x)
  rw [← sub_mul,norm_mul,T_norm,mul_one] at e
  linarith [v.slope x]

theorem short (v : Fit Y Z X n C ε) (q : 0 < m)
    (c : ∀ s, ∀ h ∈ Icc 0 D, m*h ≤ ‖wave (s+h)-wave s‖)
    (a : ∀ s, ∀ u ∈ Icc 0 δ, ‖Z (s+u) - Z s‖ < ε)
    (g : ∀ s, z ≤ ‖Z s‖)
    (b : D ≤ δ*n) (r : h ∈ Icc 0 D) (s : ℝ) :
    (z*m-2*ε)*h ≤ ‖X (s+h)-X s‖ := by
  have y := estimate (s := s) r.1 (fun x => (v.diff x).hasDerivAt)
    (fun x => (wave_d x).const_mul (Z (s/n)))
    (fun x l => frozen_error v a b s x ⟨l.1,by linarith [l.2,r.2]⟩)
  rw [← mul_sub,norm_mul] at y
  linarith [mul_le_mul (g (s/n)) (c s h r) (mul_nonneg q.le r.1) (norm_nonneg _)]

end Chord

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Chord.short
