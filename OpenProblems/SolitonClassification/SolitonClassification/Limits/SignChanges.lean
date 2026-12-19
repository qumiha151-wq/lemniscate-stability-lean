import SolitonClassification.Limits.RootMeasure

/-! # Sign-changing roots and distinct roots in physical arclength -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

def crossings (f : ℝ → ℝ) : Set ℝ := {x | f x=0 ∧
  (((∀ᶠ y in 𝓝[<] x, f y<0) ∧ ∀ᶠ y in 𝓝[>] x, 0<f y) ∨
   ((∀ᶠ y in 𝓝[<] x, 0<f y) ∧ ∀ᶠ y in 𝓝[>] x, f y<0))}

theorem simple_crossing {f : ℝ → ℝ} {x v : ℝ} (d : HasDerivAt f v x)
    (h : f x=0) (u : v≠0) : x∈crossings f := by
  have l : ∀ᶠ y in 𝓝[<] x, y<x := self_mem_nhdsWithin
  have r : ∀ᶠ y in 𝓝[>] x, x<y := self_mem_nhdsWithin
  have m : Tendsto (fun y => f y/(y-x)) (𝓝[≠] x) (𝓝 v) := by
    simpa only [slope_def_field,h,sub_zero,show slope f x=(fun y => f y/(y-x)) by
      ext y;rw [slope_def_field,h,sub_zero]] using d.tendsto_slope
  refine ⟨h,?_⟩
  rcases u.lt_or_gt with k|k
  · right
    have q := m.eventually (gt_mem_nhds k)
    constructor
    · filter_upwards [l,q.filter_mono (nhdsLT_le_nhdsNE x)] with y i e
      rcases div_neg_iff.mp e with a|a <;> linarith
    filter_upwards [r,q.filter_mono (nhdsGT_le_nhdsNE x)] with y i e
    rcases div_neg_iff.mp e with a|a <;> linarith
  left
  have q := m.eventually (lt_mem_nhds k)
  constructor
  · filter_upwards [l,q.filter_mono (nhdsLT_le_nhdsNE x)] with y i e
    rcases div_pos_iff.mp e with a|a <;> linarith
  filter_upwards [r,q.filter_mono (nhdsGT_le_nhdsNE x)] with y i e
  rcases div_pos_iff.mp e with a|a <;> linarith

namespace Profile
variable (p : Profile)

def zerosOn (s t : ℝ) (Z : Set ℝ) := Ico (p.arcAt s) (p.arcAt t) ∩ Z

theorem arcAt_strict : StrictMono p.arcAt :=
  fun _ _ h => add_lt_add_right (mul_lt_mul_of_pos_left h p.Ap) _

theorem zeros_bij (Z : Set ℝ) (s t : ℝ) :
    BijOn p.arcAt (Ico s t ∩ p.arcAt ⁻¹' Z) (p.zerosOn s t Z) := by
  refine ⟨fun x i => ⟨⟨p.arcAt_strict.monotone i.1.1,p.arcAt_strict i.1.2⟩,i.2⟩,
    p.arcAt_strict.injective.injOn,?_⟩
  intro x i
  have e : p.arcAt ((x-p.o)/p.A)=x := by
    rw [arcAt,mul_div_cancel₀ _ p.Ap.ne',add_sub_cancel]
  exact ⟨_,⟨⟨p.arcAt_strict.le_iff_le.mp (i.1.1.trans_eq e.symm),
    p.arcAt_strict.lt_iff_lt.mp (e.trans_lt i.1.2)⟩,
    by rw [mem_preimage,e];exact i.2⟩,e⟩

theorem physical_roots {Z : Set ℝ} (i : crossings p.c.k ⊆ Z)
    (j : Z ⊆ {x | p.c.k x=0}) : RootChoice p.slow (p.arcAt ⁻¹' Z) := by
  refine ⟨fun x h => ?_,?_⟩
  · exact div_eq_zero_iff.mpr (.inl (j h))
  intro x k v
  apply i
  exact simple_crossing (p.c.dk _) ((div_eq_zero_iff.mp k).resolve_right p.Ap.ne')
    (fun e => v (div_eq_zero_iff.mpr (.inl e)))

end Profile

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.simple_crossing
#print axioms ClosedSimilarity.Limits.Profile.zeros_bij
#print axioms ClosedSimilarity.Limits.Profile.physical_roots
