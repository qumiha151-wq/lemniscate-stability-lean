import SolitonClassification.Limits.VariableClock

/-! # A global phase on a compact interval without stress zeros -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits


open ClosedSimilarity.BernoulliGeometry


theorem integrate_clock {a b x u : ℝ} {r : ℝ → ℝ}
    (h : a ≤ b) (hr : ContinuousOn r (Icc a b)) :
    ∃ g : ℝ → ℝ, g x=u ∧ ∀ s ∈ Icc a b, HasDerivAt g (r s) s := by
  let f (t : ℝ) := min b (max a t)
  have d : Continuous (r ∘ f) :=
    hr.comp_continuous (by unfold f;fun_prop)
      (fun t => ⟨le_min h (le_max_left ..),min_le_left ..⟩)
  refine ⟨fun s => (∫ t in x..s, (r ∘ f) t)+u,by simp,fun s hs => ?_⟩
  have w := intervalIntegral.integral_hasDerivAt_right (d.intervalIntegrable x s)
    d.aestronglyMeasurable.stronglyMeasurableAtFilter d.continuousAt
  apply (w.add_const u).congr_deriv
  dsimp only [Function.comp_apply,f]
  rw [max_eq_right hs.1,min_eq_right hs.2]

theorem oscillator_lift {a b : ℝ} {r m v : ℝ → ℝ} (ab : a<b)
    (hr : ContinuousOn r (Icc a b))
    (hm : ∀ t ∈ Icc a b, HasDerivAt m (v t*r t) t)
    (hv : ∀ t ∈ Icc a b, HasDerivAt v (-2*m t^3*r t) t)
    (h : ∀ t ∈ Icc a b, m t^4+v t^2=1) :
    ∃ g : ℝ → ℝ, ∀ s ∈ Icc a b,
      HasDerivAt g (r s) s ∧ M (g s)=m s ∧ V (g s)=v s := by
  obtain ⟨x,hx⟩ := nonempty_Ioo.mpr ab
  obtain ⟨u,i,j⟩ := point_on_oval (h x (Ioo_subset_Icc_self hx))
  obtain ⟨g,e,k⟩ := integrate_clock (u:=u) (x:=x) ab.le hr
  let p := fun t => (M (g t),V (g t))
  let q := fun t => (m t,v t)
  have w : EqOn p q (Icc a b) := clock_unique hx hr
    (fun t ht => ((M_d (g t)).comp t (k t ht)).prodMk ((V_d (g t)).comp t (k t ht)))
    (fun t ht => (hm t ht).prodMk (hv t ht)) (by simp only [p,q,e,i,j])
  exact ⟨g,fun t ht => ⟨k t ht,Prod.mk.inj (w ht)⟩⟩

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.oscillator_lift
