import LengthGrowth.Winding.Outer
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Winding
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

/-- Zeroes distinct from x in every punctured neighbourhood of x. -/
def Accumulation (f : ℝ → ℝ) (x : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ y, y ≠ x ∧ |y-x| < δ ∧ f y = 0

variable {f d : ℝ → ℝ} {x : ℝ}

theorem Accumulation.from_frequent (h : ∃ᶠ y in 𝓝[≠] x, f y = 0) :
    Accumulation f x := by
  intro δ hδ
  have k : ∀ᶠ y in 𝓝[≠] x, dist y x < δ :=
    (Metric.eventually_nhds_iff.mpr ⟨δ,hδ,fun _ hy => hy⟩).filter_mono nhdsWithin_le_nhds
  obtain ⟨y,⟨hy,hd⟩,hne⟩ := ((h.and_eventually k).and_eventually
    eventually_mem_nhdsWithin).exists
  exact ⟨y,hne,by rwa [Real.dist_eq] at hd,hy⟩

theorem Accumulation.value (h : Accumulation f x) (hc : ContinuousAt f x) :
    f x = 0 := by
  by_contra e
  obtain ⟨δ,hδ,u⟩ := Metric.continuousAt_iff.mp hc |f x| (abs_pos.mpr e)
  obtain ⟨y,_,hy,hv⟩ := h δ hδ
  have l := u (x := y) (by rwa [Real.dist_eq])
  simp [hv,Real.dist_eq] at l

theorem Accumulation.rolle (h : Accumulation f x) (p : ∀ y, HasDerivAt f (d y) y) :
    Accumulation d x := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun s => (p s).continuousAt
  have he := h.value hc.continuousAt
  intro δ hδ
  obtain ⟨y,hne,hb,hy⟩ := h δ hδ
  rcases hne.lt_or_gt with l|l
  · obtain ⟨c,hc,h₀⟩ := exists_hasDerivAt_eq_zero l hc.continuousOn
      (hy.trans he.symm) (fun z _ => p z)
    exact ⟨c,hc.2.ne,abs_lt.mpr (by constructor <;> linarith only [abs_lt.mp hb,hc.1,hc.2,hδ]),h₀⟩
  · obtain ⟨c,hc,h₀⟩ := exists_hasDerivAt_eq_zero l hc.continuousOn
      (he.trans hy.symm) (fun z _ => p z)
    exact ⟨c,hc.1.ne',abs_lt.mpr (by constructor <;> linarith only [abs_lt.mp hb,hc.1,hc.2,hδ]),h₀⟩

/-- Rolle's theorem replaces any appeal to analyticity. -/
theorem finite_level {f : ℝ → ℝ} {b : ℝ}
    (h : ∀ x, ¬ Accumulation f x) :
    {x ∈ Icc (0:ℝ) b | f x = 0}.Finite := by
  by_contra hinf
  obtain ⟨x,_,p⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf isCompact_Icc
    (show {x ∈ Icc (0:ℝ) b | f x = 0} ⊆ Icc 0 b from fun _ hx => hx.1)
  exact h x (Accumulation.from_frequent
    ((accPt_iff_frequently_nhdsNE.mp p).mono fun _ hy => hy.2))

end LengthGrowth.Winding
#print axioms LengthGrowth.Winding.Accumulation.rolle
#print axioms LengthGrowth.Winding.finite_level
