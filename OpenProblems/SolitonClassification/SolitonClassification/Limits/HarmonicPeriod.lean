import SolitonClassification.Limits.CircleJacobian

/-! # Real-valued conserved combinations determine every harmonic period -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Phased

theorem harmonic_period {x y : ℝ → ℝ} {w L : ℝ} (h : 0<w) (p : 0<L)
    (a : ∀ t, HasDerivAt x (y t) t) (b : ∀ t, HasDerivAt y (-(w^2)*x t) t)
    (e : Function.Periodic x L) (f : Function.Periodic y L)
    {s : ℝ} (m : x s≠0) : ∃ n : ℕ, 1≤n ∧ w*L=n*(2*π) := by
  let θ t := w*(t-s)
  have k (t : ℝ) : HasDerivAt θ w t := by
    simpa only [mul_one] using (((hasDerivAt_id' t).sub_const s).const_mul w)
  let F t := w*x t*cos (θ t)-y t*sin (θ t)
  let G t := w*x t*sin (θ t)+y t*cos (θ t)
  have u (t : ℝ) : HasDerivAt F 0 t := by
    apply ((((a t).const_mul w).mul (k t).cos).sub ((b t).mul (k t).sin)).congr_deriv
    ring
  have v (t : ℝ) : HasDerivAt G 0 t := by
    apply ((((a t).const_mul w).mul (k t).sin).add ((b t).mul (k t).cos)).congr_deriv
    ring
  have U := is_const_of_deriv_eq_zero (fun t => (u t).differentiableAt)
    (fun t => (u t).deriv) (s+L) s
  have V := is_const_of_deriv_eq_zero (fun t => (v t).differentiableAt)
    (fun t => (v t).deriv) (s+L) s
  simp only [F,G,θ,e s,f s,add_sub_cancel_left,sub_self,mul_zero,cos_zero,sin_zero,
    mul_one,sub_zero,zero_add] at U V
  have i := add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (mul_ne_zero h.ne' m))
    (sq_nonneg (y s))
  have j : cos (w*L)=1 := by
    apply mul_left_cancel₀ i.ne'
    linear_combination w*x s*U+y s*V
  obtain ⟨n,d⟩ := (cos_eq_one_iff _).mp j
  have r : 0<(n:ℝ) := pos_of_mul_pos_left (d.symm ▸ mul_pos h p) (by positivity : 0≤2*π)
  have t : 0<n := by exact_mod_cast r
  exact ⟨n.toNat,by omega,by rw [←Int.cast_natCast,Int.toNat_of_nonneg t.le,d]⟩

end Phased

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Phased.harmonic_period
