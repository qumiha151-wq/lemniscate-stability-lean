import SolitonClassification.Limits.FourZeros

/-! # Disconjugacy on the short scale, with an arbitrary constant forcing -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

theorem scaled_sup {f g : ℝ → ℝ} {a b σ D : ℝ} (p : 0<σ) (u : 0≤D)
    (d : ∀ x, HasDerivAt f (g x/σ) x) (h : ∀ x∈Icc a b, |g x|≤D)
    (e : ∃ y∈Icc a b, f y=0) (x : ℝ) (i : x∈Icc a b) :
    |f x|≤D/σ*(b-a) := by
  obtain ⟨y,j,r⟩ := e
  have g' (t : ℝ) (k : t∈Icc a b) : ‖g t/σ‖ ≤ D/σ := by
    rw [Real.norm_eq_abs,abs_div,abs_of_pos p];gcongr;exact h _ k
  have w := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (d t).hasDerivWithinAt) g' j i
  rw [r,sub_zero,Real.norm_eq_abs,Real.norm_eq_abs] at w
  have v : |x-y|≤b-a := abs_le.mpr ⟨by linarith [i.1,j.2],by linarith [i.2,j.1]⟩
  exact w.trans (mul_le_mul_of_nonneg_left v (by positivity))

/-- It suffices to control the oscillation of k. In particular the
inhomogeneous constant in the third derivative need not be small. -/
theorem short_uniqueness {f g j k : ℝ → ℝ} {a b σ L : ℝ}
    (l : a≤b) (p : 0<σ) (u : 1≤L) (len : L*(b-a)<σ)
    (df : ∀ x, HasDerivAt f (g x/σ) x) (dg : ∀ x, HasDerivAt g (j x/σ) x)
    (dj : ∀ x, HasDerivAt j (k x/σ) x)
    (osc : ∀ M : ℝ, 0≤M → (∀ x∈Icc a b, |f x|≤M ∧ |g x|≤M) →
       ∀ x∈Icc a b, ∀ y∈Icc a b, |k x-k y|≤L*M)
    (ef : ∃ x∈Icc a b, f x=0) (eg : ∃ x∈Icc a b, g x=0)
    (ej : ∃ x∈Icc a b, j x=0) (ek : ∃ x∈Icc a b, k x=0) :
    ∀ x∈Icc a b, f x=0 := by
  let size (x : ℝ) := max (max |f x| |g x|) |j x|
  have c : Continuous size := continuous_iff_continuousAt.mpr fun x =>
    ((df x).continuousAt.abs.max (dg x).continuousAt.abs).max (dj x).continuousAt.abs
  obtain ⟨t,i,h⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr l) c.continuousOn
  let M := size t
  have m (x : ℝ) (v : x∈Icc a b) : (|f x|≤M ∧ |g x|≤M) ∧ |j x|≤M :=
    (and_congr_left' max_le_iff).mp (max_le_iff.mp (h v))
  have r : 0≤M := (abs_nonneg _).trans (m t i).1.1
  have q : M≤L*M := le_mul_of_one_le_left r u
  have w := r.trans q
  have s (x : ℝ) (v : x∈Icc a b) : |k x|≤L*M := by
    obtain ⟨y,o,z⟩ := ek
    simpa only [z,sub_zero] using osc M r (fun y h => (m y h).1) x v y o
  have n : M≤L*M/σ*(b-a) :=
    max_le (max_le (scaled_sup p w df (fun x v => (m x v).1.2.trans q) ef t i)
      (scaled_sup p w dg (fun x v => (m x v).2.trans q) eg t i))
      (scaled_sup p w dj s ej t i)
  have zero : M=0 := by
    by_contra e
    have y := mul_lt_mul_of_pos_left len (lt_of_le_of_ne r (Ne.symm e))
    rw [div_mul_eq_mul_div,le_div_iff₀ p] at n
    linarith
  exact fun x v => abs_nonpos_iff.mp ((m x v).1.1.trans_eq zero)

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.short_uniqueness
