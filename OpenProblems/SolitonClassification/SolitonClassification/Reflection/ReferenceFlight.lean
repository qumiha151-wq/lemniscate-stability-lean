import SolitonClassification.Reflection.QuarterEndpoint

/-! # An explicit reference for arbitrary scaled phase length -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Reflection
open SlowStress

def reference (t H s : ℝ) := orbit t (H*s)

theorem velocity_scale (H w x y ψ : ℝ) :
    H • velocity (1/w) x y w ψ=velocity (H/w) x y w ψ := by
  unfold velocity
  ext <;> simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring

theorem reference_solves {t : ℝ} (d : 0<t) (H : ℝ) :
    readFive.Solves field region ⊤ (H,0) (initial t) (reference t H) := by
  constructor
  · rw [reference,mul_zero,orbit_zero d]
  · intro s _
    exact region_zero _ (width_pos d _)
  intro s _
  have h := (orbit_d d (H*s)).scomp s ((hasDerivAt_id' s).const_mul H)
  rw [mul_one,velocity_scale] at h
  unfold reference orbit
  rw [at_top _ _ _ _ _ _ _ (width_pos d _)]
  exact h.hasDerivWithinAt

theorem unique_reference {t H : ℝ} (d : 0<t) {z : ℝ → State}
    (v : readFive.Solves field region ⊤ (H,0) (initial t) z) :
    EqOn z (reference t H) (Icc 0 1) :=
  v.unique (reference_solves d H) region_open field_cd

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.reference_solves
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.unique_reference
