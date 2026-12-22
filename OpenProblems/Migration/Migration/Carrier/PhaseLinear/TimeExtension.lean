import Migration.Carrier.PhaseLinear.LowerTime

/-! # A smooth time substitution fixed on the prescribed strip -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace PhaseLinear

open Frequency Evolution Macro MovingFrame
variable {a b d t x ε : ℝ} {Y : ℝ → ℝ → ℂ}

def restrictTime (a b ε t : ℝ) := -lower (-b) ε (-lower a ε t)

theorem restrict_smooth (a b ε : ℝ) : ContDiff ℝ ∞ (restrictTime a b ε) :=
  ((lower_smooth (-b) ε).comp (lower_smooth a ε).neg).neg

theorem restrict_eq (s : 0 < ε) (h : t ∈ Icc a b) : restrictTime a b ε t = t := by
  rw [restrictTime,lower_eq s h.1,lower_eq s (neg_le_neg h.2),neg_neg]

theorem restrict_mem (s : 0 < ε) (l : a ≤ b) (t : ℝ) :
    restrictTime a b ε t ∈ Icc (a-ε) (b+ε) := by
  constructor
  · exact le_neg.mpr (lower_le s (neg_le_neg ((sub_le_self a s.le).trans l))
      (neg_le_neg (lower_ge s a t)))
  unfold restrictTime
  linarith [lower_ge s (-b) (-lower a ε t)]

theorem restrict_contDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × ℝ → E} (s : 0 < ε) (l : a ≤ b)
    (h : ∀ t ∈ Icc (a-ε) (b+ε), ∀ x, ContDiffAt ℝ ∞ f (t,x)) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => f (restrictTime a b ε p.1,p.2)) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  exact (h _ (restrict_mem s l z.1) z.2).comp z
    (((restrict_smooth a b ε).comp contDiff_fst).prodMk contDiff_snd).contDiffAt

end PhaseLinear

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.PhaseLinear.restrict_smooth
#print axioms MigrationGeometry.Carrier.PhaseLinear.restrict_eq
#print axioms MigrationGeometry.Carrier.PhaseLinear.restrict_mem
#print axioms MigrationGeometry.Carrier.PhaseLinear.restrict_contDiff
