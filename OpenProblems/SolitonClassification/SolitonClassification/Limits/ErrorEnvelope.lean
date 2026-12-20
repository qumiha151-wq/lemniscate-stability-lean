import SolitonClassification.Limits.ErrorSamples

/-! # Uniform local Lipschitz bound in the two forcing variables -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

namespace Arc
variable (p : Arc)

structure Inside (t L : ℝ) : Prop where
  x : |p.x t|≤L
  y : |p.y t|≤L
  w : 0<p.w t
  small : p.w t≤1
  inv : (p.w t)⁻¹≤L

theorem split_size {q a b : ℝ} (i : |a|≤q) (j : |b|≤q) :
    ∃ r s : ℝ, |r|≤1 ∧ |s|≤1 ∧ a=q*r ∧ b=q*s := by
  rcases (abs_nonneg a).trans i |>.eq_or_lt with v|v
  · subst q
    exact ⟨0,0,by norm_num,by norm_num,by simpa using i,by simpa using j⟩
  refine ⟨a/q,b/q,?_,?_,(mul_div_cancel₀ _ v.ne').symm,(mul_div_cancel₀ _ v.ne').symm⟩
  · rwa [abs_div,abs_of_pos v,div_le_iff₀ v,one_mul]
  rwa [abs_div,abs_of_pos v,div_le_iff₀ v,one_mul]

theorem force_limit {L : ℝ} (l : 1≤L) :
    ∃ M : ℝ, 0<M ∧ ∀ (p : Arc) (e a b t q : ℝ), p.Inside t L → |e|≤1 →
      |a|≤q → |b|≤q → ‖p.forcing e a b t‖≤q*M := by
  obtain ⟨R,r,f⟩ := compact_samples L riseRe riseRe_c
  obtain ⟨I,i,g⟩ := compact_samples L riseIm riseIm_c
  refine ⟨R+I,by positivity,fun p e a b t q d u h k => ?_⟩
  have v := (abs_nonneg a).trans h
  obtain ⟨x,y,s,z,rfl,rfl⟩ := split_size h k
  have w : |p.w t|≤L := (abs_of_pos d.w).le.trans (d.small.trans l)
  have j : |e^2/p.w t|≤L := by
    rw [abs_of_nonneg (div_nonneg (sq_nonneg _) d.w.le),div_eq_mul_inv]
    exact (mul_le_of_le_one_left (inv_nonneg.mpr d.w.le)
      (by simpa using sq_le_sq.mpr (u.trans (le_abs_self _)))).trans d.inv
  rw [forcing,norm_mul,spin_unit,one_mul,factorRe,factorIm]
  apply (norm_add_le _ _).trans
  rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg v,mul_add]
  exact add_le_add
    (mul_le_mul_of_nonneg_left
      (f _ _ _ _ _ _ _ d.x d.y w (u.trans l) (s.trans l) (z.trans l) j _) v)
    (mul_le_mul_of_nonneg_left
      (g _ _ _ _ _ _ _ d.x d.y w (u.trans l) (s.trans l) (z.trans l) j _) v)

end Arc

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Arc.force_limit
