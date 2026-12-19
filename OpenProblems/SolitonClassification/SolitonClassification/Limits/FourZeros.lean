import SolitonClassification.Limits.ArcCorrector

/-! # Four distinct zeros and the three successive Rolle points -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

theorem at_most_three {Z : Set ℝ}
    (h : ∀ a∈Z, ∀ b∈Z, ∀ c∈Z, ∀ d∈Z, a<b → b<c → c<d → False) :
    Z.Finite ∧ Z.ncard≤3 := by
  have u (s : Set ℝ) (i : s⊆Z) (e : s.ncard=4) : False := by
    have j := finite_of_ncard_ne_zero (show s.ncard≠0 by omega)
    have v : j.toFinset.card=4 := by
      rw [←ncard_coe_finset,Finite.coe_toFinset,e]
    let f := j.toFinset.orderEmbOfFin v
    have m (a : Fin 4) : f a∈Z :=
      i (j.mem_toFinset.mp (Finset.orderEmbOfFin_mem _ v a))
    exact h _ (m 0) _ (m 1) _ (m 2) _ (m 3) (f.strictMono (by decide))
      (f.strictMono (by decide)) (f.strictMono (by decide))
  constructor
  · by_contra w
    obtain ⟨s,i,_,e⟩ := Infinite.exists_subset_ncard_eq w 4
    exact u s i e
  by_contra! w
  obtain ⟨s,i,e⟩ := exists_subset_card_eq (show 4≤Z.ncard by omega)
  exact u s i e

theorem scaled_rolle {f g : ℝ → ℝ} {a b σ : ℝ} (p : 0<σ)
    (d : ∀ x, HasDerivAt f (g x/σ) x) (l : a<b) (u : f a=0) (v : f b=0) :
    ∃ x∈Ioo a b, g x=0 := by
  obtain ⟨x,h,e⟩ := exists_hasDerivAt_eq_zero (f':=fun y => g y/σ) l
    (fun y _ => (d y).continuousAt.continuousWithinAt) (u.trans v.symm) (fun y _ => d y)
  exact ⟨x,h,(div_eq_zero_iff.mp e).resolve_right p.ne'⟩

theorem three_rolle {f g j k : ℝ → ℝ} {a b c d σ : ℝ} (p : 0<σ)
    (df : ∀ x, HasDerivAt f (g x/σ) x) (dg : ∀ x, HasDerivAt g (j x/σ) x)
    (dj : ∀ x, HasDerivAt j (k x/σ) x)
    (l : a<b) (m : b<c) (n : c<d) (u : f a=0) (v : f b=0) (w : f c=0) (e : f d=0) :
    (∃ x∈Icc a d, g x=0) ∧ (∃ x∈Icc a d, j x=0) ∧ (∃ x∈Icc a d, k x=0) := by
  obtain ⟨x,⟨i,o⟩,q⟩ := scaled_rolle p df l u v
  obtain ⟨y,⟨r,s⟩,z⟩ := scaled_rolle p df m v w
  obtain ⟨t,⟨h,b'⟩,t'⟩ := scaled_rolle p df n w e
  obtain ⟨X,⟨i',o'⟩,q'⟩ := scaled_rolle p dg (o.trans r) q z
  obtain ⟨Y,⟨r',s'⟩,z'⟩ := scaled_rolle p dg (s.trans h) z t'
  obtain ⟨T,⟨g',f'⟩,T'⟩ := scaled_rolle p dj (o'.trans r') q' z'
  exact ⟨⟨x,⟨i.le,by linarith⟩,q⟩,⟨X,⟨by linarith,by linarith⟩,q'⟩,
    ⟨T,⟨by linarith,by linarith⟩,T'⟩⟩

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.at_most_three
#print axioms ClosedSimilarity.Limits.three_rolle
