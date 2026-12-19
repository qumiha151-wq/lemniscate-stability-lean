import SolitonClassification.Limits.ArcCorrector

/-! # Counting a strictly increasing phase on a half-open interval -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

theorem integer_interval {a b : ℝ} (l : a≤b) :
    |((Ico ⌈a⌉ ⌈b⌉).ncard:ℝ)-(b-a)|≤1 := by
  have p := sub_nonneg.mpr (Int.ceil_mono l)
  rw [←Finset.coe_Ico,ncard_coe_finset,Int.card_Ico,
    show (((⌈b⌉-⌈a⌉).toNat:ℕ):ℝ)=((⌈b⌉-⌈a⌉:ℤ):ℝ) by
      exact_mod_cast Int.toNat_of_nonneg p,Int.cast_sub]
  exact abs_le.mpr ⟨by linarith [Int.le_ceil b,Int.ceil_lt_add_one a],
    by linarith [Int.le_ceil a,Int.ceil_lt_add_one b]⟩

theorem count_lattice {s t : ℝ} {Z : Set ℝ} {g : ℝ → ℝ}
    (l : s≤t) (c : ContinuousOn g (Icc s t)) (m : StrictMonoOn g (Icc s t))
    (e : ∀ x∈Icc s t, x∈Z ↔ ∃ n : ℤ, g x=n) :
    (Ico s t ∩ Z).Finite ∧ |((Ico s t ∩ Z).ncard:ℝ)-(g t-g s)|≤1 := by
  have a := left_mem_Icc.mpr l
  have b := right_mem_Icc.mpr l
  have j {x : ℝ} (i : x∈Ico s t ∩ Z) : (⌈g x⌉:ℝ)=g x := by
    obtain ⟨n,u⟩ := (e x (Ico_subset_Icc_self i.1)).mp i.2
    rw [u,Int.ceil_intCast]
  have r : BijOn (fun x => ⌈g x⌉) (Ico s t ∩ Z) (Ico ⌈g s⌉ ⌈g t⌉) := by
    refine ⟨?_,?_,?_⟩
    · intro x i
      have u := Ico_subset_Icc_self i.1
      exact ⟨Int.ceil_mono (m.monotoneOn a u i.1.1),
        Int.lt_ceil.mpr ((j i).trans_lt (m u b i.1.2))⟩
    · intro x ix y iy h
      apply m.injOn (Ico_subset_Icc_self ix.1) (Ico_subset_Icc_self iy.1)
      exact (j ix).symm.trans ((congrArg Int.cast h).trans (j iy))
    intro n i
    have k := Int.lt_ceil.mp i.2
    obtain ⟨x,u,v⟩ := intermediate_value_Icc l c
      (show (n:ℝ)∈Icc (g s) (g t) from ⟨Int.ceil_le.mp i.1,k.le⟩)
    exact ⟨x,⟨⟨u.1,(m.lt_iff_lt u b).mp (v.trans_lt k)⟩,(e x u).mpr ⟨n,v⟩⟩,
      by simp only [v,Int.ceil_intCast]⟩
  exact ⟨Finite.of_injOn r.mapsTo r.injOn (finite_Ico _ _),
    by rw [r.ncard_eq];exact integer_interval (m.monotoneOn a b l)⟩

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.count_lattice
