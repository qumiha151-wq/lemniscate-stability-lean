import SolitonClassification.Limits.Packing

/-! # Sharp local control of the number of traversals above a radius threshold -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Chain
variable {Y W : ℝ → ℂ} {s t c d : ℝ} (a : Chain Y W)
include a

theorem count_span {δ : ℝ} (e : 0<δ) (l : s≤t)
    (K : Finset ℝ) (m : ∀ x∈K, x∈meeting Y W s t) (h : ∀ x∈K, δ≤halfSpan W x) :
    (K.card:ℝ)*(2*δ) ≤ t-s+4*δ := by
  let f x := max (s-2*δ) (leftEnd W x)
  let g x := f x+2*δ
  have k (x) (i : x∈K) : g x ≤ rightEnd W x := by
    have p := (m x i).2.1
    unfold g f
    rw [←le_sub_iff_add_le,max_le_iff]
    unfold rightEnd leftEnd at *
    exact ⟨by linarith,by linarith [h x i]⟩
  have j (x) (i : x∈K) : s-2*δ≤f x ∧ f x≤g x ∧ g x≤t+2*δ := by
    have v : f x ≤ t := max_le (by linarith) (m x i).2.2
    unfold g
    exact ⟨le_max_left _ _,by linarith,by linarith⟩
  have u := pack_windows K (show s-2*δ ≤ t+2*δ by linarith) j
    (fun x i y r b => (k x i).trans
      ((a.ordered (m x i).1 (m y r).1 b).trans (le_max_right _ _)))
  simp only [g,add_sub_cancel_left,Finset.sum_const,nsmul_eq_mul] at u
  linarith

theorem count_amplitude {δ : ℝ} (e : 0<δ) (l : s≤t)
    (K : Finset ℝ) (m : ∀ x∈K, x∈meeting Y W s t) (h : ∀ x∈K, δ≤amplitude W x) :
    (K.card:ℝ) ≤ 2+(t-s)*γ/(2*δ) := by
  have v := a.count_span (div_pos e γ_pos) l K m
    (fun x i => (div_le_iff₀ γ_pos).mpr (by rw [mul_comm];exact h x i))
  rw [←sub_le_iff_le_add',le_div_iff₀ (by positivity : 0<2*δ)]
  field_simp [γ_pos] at v
  rw [mul_add,mul_div_cancel₀ _ γ_pos.ne'] at v
  linarith

theorem finite_above {δ : ℝ} (e : 0<δ) (l : s≤t) :
    {c∈meeting Y W s t | δ≤amplitude W c}.Finite := by
  by_contra j
  obtain ⟨n,hn⟩ := exists_nat_gt (2+(t-s)*γ/(2*δ))
  obtain ⟨K,m,i⟩ := Set.Infinite.exists_subset_card_eq j n
  have w := a.count_amplitude e l K (fun _ hx => (m hx).1) (fun _ hx => (m hx).2)
  rw [i] at w
  exact hn.not_ge w

end Chain

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Chain.count_span
#print axioms ClosedSimilarity.Limits.Chain.count_amplitude
#print axioms ClosedSimilarity.Limits.Chain.finite_above
