import Migration.Carrier.LongPeriod.SliceNorm

/-! # Exact reconstruction of the high-frequency projection, including the boundary -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace LongPeriod
open Frequency Evolution
variable {N r m l q : ℤ} {j k : ℕ}
variable {η ρ : ℝ}
variable {E : Type*} [NormedAddCommGroup E] {f : ℤ → E}

def high (N : ℤ) (η : ℝ) (f : ℤ → E) (q : ℤ) :=
  if η ≤ |waveNo N (residueNo N q)| then f q else 0

theorem coset_slice (p : 0 < N) (f : ℤ → E) (i : Band N η) (q : ℤ) :
    coset N i (slice f i) q = if residueNo N q = (i:ℤ) then f q else 0 := by
  by_cases h : N ∣ q-i
  · obtain ⟨l,w⟩ := h
    have e : q = i + N*l := by omega
    rw [e,coset_at p,(band i).1.recover p,if_pos rfl]
    rfl
  have u : residueNo N q ≠ i := by
    intro v
    apply h
    refine ⟨nearest N q,?_⟩
    have y := decompose N q
    rw [v] at y
    omega
  rw [coset_out h,if_neg u]

theorem high_sum (p : 0 < N) (η : ℝ) (f : ℤ → E) :
    ∑ i : Band N η, coset N i (slice f i) = high N η f := by
  funext q
  rw [Finset.sum_apply,high]
  simp_rw [coset_slice p]
  split
  · next a =>
      let i : Band N η := ⟨residueNo N q,in_outer p (centered p q) a⟩
      rw [Finset.sum_eq_single i]
      · exact if_pos rfl
      · intro b _ w
        exact if_neg (fun v => w (Subtype.ext v.symm))
      simp
  next a =>
    apply Finset.sum_eq_zero
    intro i _
    apply if_neg
    intro e
    apply a
    rw [e]
    exact (band i).2

end LongPeriod

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.LongPeriod.coset_slice
#print axioms MigrationGeometry.Carrier.LongPeriod.high_sum
