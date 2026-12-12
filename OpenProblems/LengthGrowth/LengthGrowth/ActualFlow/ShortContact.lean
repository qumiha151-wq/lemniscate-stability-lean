import LengthGrowth.ActualFlow.ShortLinear
noncomputable section
open Real Set
namespace LengthGrowth.RotatingFront.Short
open Matching Tail

/-- First contact for continuous paths. The differential inequality
is needed only at interior points below the proposed ceiling. -/
theorem first_contact {c : Control} {Y : ℝ → State} {a b μ I R D : ℝ}
    (hμ : 0 ≤ μ) (hR : 0 ≤ R)
    (linear : ∀ s ∈ Icc a b, LinearBound c Y a s μ)
    (strict : exp (μ*(b-a)) * (I + c.C*(b-a)*R) < D)
    (e : ℝ → V4) (hc : ContinuousOn e (Icc a b)) (hi : c.rho (e a) ≤ I)
    (force : ∀ t ∈ Ioo a b, c.rho (e t) ≤ D →
      ∃ v, HasDerivAt e v t ∧ ‖v - lin (Y t) (e t)‖ ≤ R) :
    ∀ t ∈ Icc a b, c.rho (e t) < D := by
  intro t ht
  by_contra! h
  let S := {s ∈ Icc a b | D ≤ c.rho (e s)}
  have closed : IsClosed S := isClosed_Icc.isClosed_le continuousOn_const
    (c.cont.comp_continuousOn hc)
  have compact : IsCompact S := isCompact_Icc.of_isClosed_subset closed (fun _ hs => hs.1)
  obtain ⟨s,hs,hmin⟩ := compact.exists_isMinOn (f := id) ⟨t,ht,h⟩ continuousOn_id
  have sub : Icc a s ⊆ Icc a b := Icc_subset_Icc_right hs.1.2
  have cmp := linear s hs.1 e R hs.1.1 hR (hc.mono sub) (by
    intro u hu
    have hu' : u ∈ Ioo a b := ⟨hu.1,hu.2.trans_le hs.1.2⟩
    apply force u hu'
    by_contra! hbad
    exact hu.2.not_ge (hmin (show u ∈ S from ⟨Ioo_subset_Icc_self hu',hbad.le⟩)))
  refine strict.not_ge (hs.2.trans (cmp.trans ?_))
  have ha := c.positive (e a)
  have hab := sub_nonneg.mpr hs.1.1
  have hab' := sub_nonneg.mpr (hs.1.1.trans hs.1.2)
  have hC := c.nonneg
  have hI := ha.trans hi
  have hsb := hs.1.2
  gcongr

end LengthGrowth.RotatingFront.Short
