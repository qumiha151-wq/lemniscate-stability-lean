import Migration.ClockworkLink

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel
open Filter
open scoped Topology
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false


open PhysicalModes
namespace AngleRecovery

namespace Parametric

open Flow GeometricRate ProjectedAngle


namespace Panel

open Evolution HeightWeight

variable (P : ℕ → Panel)

/-- This gate only compares the length of a restarted orbit with the
length of the projected reference at a common observation. -/
def Safe (j : ℕ) (a : ℝ) : Prop :=
  ∀ i ≤ j, ∀ s ∈ Icc 0 (P i).S, (i = j → s ≤ a) →
    |(P j).measureAt a ((P i).t s) - (P i).measureAt s ((P i).t s)| < 1/400

private def failAt (j i : ℕ) : Set ℝ :=
  Prod.fst '' ((Icc 0 (P j).S ×ˢ Icc 0 (P i).S) ∩
    {z | i = j → z.2 ≤ z.1} ∩
    {z | 1/400 ≤ |(P j).measureAt z.1 ((P i).t z.2) - (P i).measureAt z.2 ((P i).t z.2)|})

private theorem compact_fail (j i : ℕ) : IsCompact (failAt P j i) := by
  have t := (P i).st.continuous.comp (continuous_snd (X:=ℝ))
  have f := (P j).measureAt_cont.comp (continuous_fst.prodMk t)
  have g := (P i).measureAt_cont.comp (continuous_snd.prodMk t)
  have r : IsClosed {z : ℝ × ℝ | i = j → z.2 ≤ z.1} := by
    by_cases h : i = j
    · simp only [h,forall_const]
      exact isClosed_le continuous_snd continuous_fst
    · simp [h]
  exact (((isCompact_Icc.prod isCompact_Icc).inter_right r).inter_right
    (isClosed_le continuous_const (f.sub g).abs)).image continuous_fst

theorem first_failure {j : ℕ} {b : ℝ} (hb : b ∈ Icc 0 (P j).S) (bad : ¬ Safe P j b) :
    ∃ a ∈ Icc 0 (P j).S, ¬ Safe P j a ∧ ∀ v ∈ Ioo 0 a, Safe P j v := by
  let U := ⋃ i ∈ Finset.range (j+1), failAt P j i
  have compact : IsCompact U := (Finset.range (j+1)).isCompact_biUnion (fun i _ => compact_fail P j i)
  have enter (x : ℝ) (hx : x ∈ Icc 0 (P j).S) (h : ¬ Safe P j x) : x ∈ U := by
    unfold Safe at h
    push Not at h
    obtain ⟨i,hi,s,hs,limit,c⟩ := h
    exact mem_iUnion₂.mpr ⟨i,Finset.mem_range.mpr (Nat.lt_succ_of_le hi),
      (x,s),⟨⟨⟨hx,hs⟩,limit⟩,c⟩,rfl⟩
  obtain ⟨a,mem,least⟩ := compact.exists_isLeast ⟨b,enter b hb bad⟩
  obtain ⟨i,hi,⟨x,s⟩,⟨⟨⟨hx,hs⟩,limit⟩,c⟩,rfl⟩ := mem_iUnion₂.mp mem
  have ij := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  refine ⟨x,hx,fun h => not_lt_of_ge c (h i ij s hs limit),?_⟩
  intro v hv
  by_contra h
  exact not_lt_of_ge (least (enter v ⟨hv.1.le,hv.2.le.trans hx.2⟩ h)) hv.2

end Panel


end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.first_failure
