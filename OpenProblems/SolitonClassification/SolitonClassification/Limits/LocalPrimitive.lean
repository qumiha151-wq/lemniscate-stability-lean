import SolitonClassification.Limits.BendingDensity

/-! # Passage to the limit in the stress flux including at stress zeros -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

theorem inner_rate {f : ℝ → ℂ} {t : ℝ} {v : ℂ} (d : HasDerivAt f v t) (W : ℂ) :
    HasDerivAt (fun x => inner ℝ (f x) W) (inner ℝ v W) t := by
  apply (d.inner ℝ (hasDerivAt_const t W)).congr_deriv
  rw [inner_zero_right,zero_add]

theorem real_derivative_limit {x : ℝ} {f : ℕ → ℝ → ℝ} {F : ℝ → ℝ}
    {u : ℕ × ℝ → ℝ}
    (e : ∀ t, Tendsto (fun n => f n t) atTop (𝓝 (F t)))
    (d : ∀ p : ℕ × ℝ, HasDerivAt (f p.1) (u p) p.2)
    (l : Tendsto u (focus x) (𝓝 0)) : HasDerivAt F 0 x := by
  have h := derivative_limit (x:=x) (f:=fun n t => (f n t:ℂ)) (F:=fun t => (F t:ℂ))
    (fun t => (e t).ofReal) (Eventually.of_forall fun p => (d p).ofReal_comp) l.ofReal
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h

namespace Convergence
variable {z : ℕ → Motion} {Y W : ℝ → ℂ} {x : ℝ} (a : Convergence z Y W)
include a


theorem primitive_flat {f : ℝ → ℝ} (x : ℝ)
    (i : ∀ t, Tendsto (fun n => (z n).primitive t) atTop (𝓝 (f t))) :
    HasDerivAt (fun t => f t-inner ℝ (Y t) (W x)) 0 x := by
  let r := fun p : ℕ × ℝ => (z p.1).density p.2-inner ℝ ((z p.1).T p.2) (W x)
  apply real_derivative_limit (f:=fun n t => (z n).primitive t-inner ℝ ((z n).Y t) (W x)) (u:=r)
  · exact fun t => (i t).sub ((a.point t).inner tendsto_const_nhds)
  · exact fun p => ((z p.1).primitive_d p.2).sub (inner_rate ((z p.1).dY p.2) (W x))
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun p => (z p.1).approx (W x) p.2)
      (tendsto_iff_norm_sub_tendsto_zero.mp (a.stress x))

theorem primitive_law {f : ℝ → ℝ} (x : ℝ)
    (i : ∀ t, Tendsto (fun n => (z n).primitive t) atTop (𝓝 (f t))) :
    HasDerivAt f (γ*‖W x‖) x := by
  have h := a.primitive_flat x i
  by_cases q : W x=0
  · simpa only [q,norm_zero,mul_zero,inner_zero_right,sub_zero] using h
  have k := h.add (inner_rate (a.velocity (norm_pos_iff.mpr q)) (W x))
  simp only [←Pi.sub_def,sub_add_cancel,zero_add] at k
  apply k.congr_deriv
  have p := norm_pos_iff.mpr q
  rw [axis,div_eq_inv_mul,mul_comm _ (γ:ℂ),←Complex.ofReal_inv,
    ←Complex.real_smul,←Complex.real_smul,real_inner_smul_left,real_inner_smul_left,
    real_inner_self_eq_norm_sq]
  field_simp
end Convergence

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Convergence.primitive_law
