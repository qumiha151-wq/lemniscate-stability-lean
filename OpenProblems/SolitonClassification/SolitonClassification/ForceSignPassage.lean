import Mathlib.Analysis.Calculus.DerivativeTest

noncomputable section
open Filter Set SignType
open scoped Topology
namespace ClosedSimilarity

/-- A strict negative-to-positive passage, permitting a horizontal tangent. -/
def PositivePassage (f:ℝ→ℝ) (s:ℝ) : Prop :=
  f s=0 ∧ (∀ᶠ x in 𝓝[<] s, f x<0) ∧ (∀ᶠ x in 𝓝[>] s, 0<f x)

/-- A strict positive-to-negative passage. -/
def NegativePassage (f:ℝ→ℝ) (s:ℝ) : Prop :=
  f s=0 ∧ (∀ᶠ x in 𝓝[<] s, 0<f x) ∧ (∀ᶠ x in 𝓝[>] s, f x<0)

theorem PositivePassage.deriv_nonneg {f:ℝ→ℝ} {s:ℝ} (h:PositivePassage f s) : 0≤deriv f s := by
  by_contra! neg
  have p:∀ᶠ x in 𝓝[>] s,sign (f x)=sign (s-x) :=
    nhdsWithin_le_nhds (eventually_nhdsWithin_sign_eq_of_deriv_neg neg h.1)
  obtain ⟨x,⟨ex,fx⟩,hx⟩:=((p.and h.2.2).and self_mem_nhdsWithin).exists
  change s<x at hx
  rw [sign_pos fx,sign_neg (sub_neg.mpr hx)] at ex
  contradiction

theorem NegativePassage.deriv_nonpos {f:ℝ→ℝ} {s:ℝ} (h:NegativePassage f s) : deriv f s≤0 := by
  by_contra! pos
  have p:∀ᶠ x in 𝓝[>] s,sign (f x)=sign (x-s) :=
    nhdsWithin_le_nhds (eventually_nhdsWithin_sign_eq_of_deriv_pos pos h.1)
  obtain ⟨x,⟨ex,fx⟩,hx⟩:=((p.and h.2.2).and self_mem_nhdsWithin).exists
  change s<x at hx
  rw [sign_neg fx,sign_pos (sub_pos.mpr hx)] at ex
  contradiction

private theorem second_zero_of_both {f:ℝ→ℝ} {s:ℝ} (df:deriv f s=0) (cf:ContinuousAt f s)
    (mn:¬IsLocalMin f s) (mx:¬IsLocalMax f s) : deriv (deriv f) s=0 := by
  rcases lt_trichotomy (deriv (deriv f) s) 0 with neg|zero|pos
  · exact (mx (isLocalMax_of_deriv_deriv_neg neg df cf)).elim
  · exact zero
  · exact (mn (isLocalMin_of_deriv_deriv_pos pos df cf)).elim

theorem PositivePassage.second_zero {f:ℝ→ℝ} {s:ℝ} (h:PositivePassage f s) (df:deriv f s=0)
    (cf:ContinuousAt f s) : deriv (deriv f) s=0 := by
  apply second_zero_of_both df cf
  · intro mn
    have e:∀ᶠ x in 𝓝[<] s, f s≤f x := nhdsWithin_le_nhds mn
    obtain ⟨x,lo,hi⟩:=(e.and h.2.1).exists
    rw [h.1] at lo;linarith
  · intro mx
    have e:∀ᶠ x in 𝓝[>] s, f x≤f s := nhdsWithin_le_nhds mx
    obtain ⟨x,lo,hi⟩:=(e.and h.2.2).exists
    rw [h.1] at lo;linarith

theorem NegativePassage.second_zero {f:ℝ→ℝ} {s:ℝ} (h:NegativePassage f s) (df:deriv f s=0)
    (cf:ContinuousAt f s) : deriv (deriv f) s=0 := by
  apply second_zero_of_both df cf
  · intro mn
    have e:∀ᶠ x in 𝓝[>] s, f s≤f x := nhdsWithin_le_nhds mn
    obtain ⟨x,lo,hi⟩:=(e.and h.2.2).exists
    rw [h.1] at lo;linarith
  · intro mx
    have e:∀ᶠ x in 𝓝[<] s, f x≤f s := nhdsWithin_le_nhds mx
    obtain ⟨x,lo,hi⟩:=(e.and h.2.1).exists
    rw [h.1] at lo;linarith

end ClosedSimilarity
