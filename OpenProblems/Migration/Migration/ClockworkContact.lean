import Migration.ClockworkTransfer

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

abbrev Test := ℕ → ℕ → ℝ × ℝ → Prop

variable (P : ℕ → Panel) (G : Test)

def AllSlices (j : ℕ) (a : ℝ) : Prop :=
  ∀ i ≤ j, ∀ s ∈ Icc 0 (P i).S, (i = j → s ≤ a) → G j i (a,s)

private def misses (j i : ℕ) : Set ℝ :=
  Prod.fst '' ((Icc 0 (P j).S ×ˢ Icc 0 (P i).S) ∩
    {z | i = j → z.2 ≤ z.1} ∩ {z | G j i z}ᶜ)

private theorem misses_compact (j i : ℕ) (op : IsOpen {z | G j i z}) :
    IsCompact (misses P G j i) := by
  have r : IsClosed {z : ℝ × ℝ | i = j → z.2 ≤ z.1} := by
    by_cases h : i = j
    · simp only [h,forall_const]
      exact isClosed_le continuous_snd continuous_fst
    · simp [h]
  exact (((isCompact_Icc.prod isCompact_Icc).inter_right r).inter_right
    op.isClosed_compl).image continuous_fst

theorem first_contact {j : ℕ} {b : ℝ} (op : ∀ i ≤ j, IsOpen {z | G j i z})
    (hb : b ∈ Icc 0 (P j).S) (bad : ¬ AllSlices P G j b) :
    ∃ a ∈ Icc 0 (P j).S, ¬ AllSlices P G j a ∧
       ∀ v ∈ Ico 0 a, AllSlices P G j v := by
  let U := ⋃ i ∈ Finset.range (j+1), misses P G j i
  have compact : IsCompact U := (Finset.range (j+1)).isCompact_biUnion (fun i hi =>
    misses_compact P G j i (op i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))))
  have enter (x : ℝ) (hx : x ∈ Icc 0 (P j).S) (h : ¬ AllSlices P G j x) : x ∈ U := by
    unfold AllSlices at h
    push Not at h
    obtain ⟨i,hi,s,hs,limit,c⟩ := h
    exact mem_iUnion₂.mpr ⟨i,Finset.mem_range.mpr (Nat.lt_succ_of_le hi),
      (x,s),⟨⟨⟨hx,hs⟩,limit⟩,c⟩,rfl⟩
  obtain ⟨a,mem,least⟩ := compact.exists_isLeast ⟨b,enter b hb bad⟩
  obtain ⟨i,hi,⟨x,s⟩,⟨⟨⟨hx,hs⟩,limit⟩,c⟩,rfl⟩ := mem_iUnion₂.mp mem
  have ij := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  refine ⟨x,hx,fun h => c (h i ij s hs limit),?_⟩
  intro v hv
  by_contra h
  exact not_lt_of_ge (least (enter v ⟨hv.1,hv.2.le.trans hx.2⟩ h)) hv.2

theorem limit_slices {j : ℕ} {a : ℝ} (ha : 0 < a)
    (cl : ∀ i ≤ j, IsClosed {z | G j i z})
    (earlier : ∀ v ∈ Ico 0 a, AllSlices P G j v) :
    AllSlices P G j a := by
  intro i hi s hs w
  let r := fun v : ℝ => if i = j then min s v else s
  have cr : Continuous r := by
    by_cases e : i = j
    · simp only [r,e,if_true]; exact continuous_const.min continuous_id
    · simp only [r,e,if_false]; exact continuous_const
  have d : IsClosed {v : ℝ | G j i (v,r v)} :=
    (cl i hi).preimage (continuous_id.prodMk cr)
  have sub : Ico 0 a ⊆ {v : ℝ | G j i (v,r v)} := by
    intro v hv
    apply earlier v hv i hi (r v)
    · by_cases e : i = j
      · rw [show r v = min s v by simp [r,e]]
        exact ⟨le_min hs.1 hv.1,(min_le_left ..).trans hs.2⟩
      · simpa only [r,e,if_false] using hs
    · intro e; simp [r,e]
  have eq : r a = s := by
    by_cases e : i = j
    · simp [r,e,min_eq_left (w e)]
    · simp [r,e]
  have endmem : a ∈ closure (Ico 0 a) := by rw [closure_Ico ha.ne]; exact ⟨ha.le,le_rfl⟩
  have y : G j i (a,r a) := closure_minimal sub d endmem
  rwa [eq] at y

end Panel


end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.first_contact
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.limit_slices
