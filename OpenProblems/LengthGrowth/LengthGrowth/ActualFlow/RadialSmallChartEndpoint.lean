import LengthGrowth.ActualFlow.RadialForwardEndpoint

noncomputable section
open Set Filter
open scoped Topology ContDiff
open LengthGrowth.ActualFlow
namespace LengthGrowth.RadialWiener

/-- Smooth small normalized polar slices supply the endpoint inequalities
and the earlier lift simultaneously. No chart data are requested at T. -/
theorem forward_chart_from_small_material_graphs (D : ForwardImmersion) {T A : ℝ} (ht : 0<T) (ha : 0<A)
    (R : ℝ → ℝ) (cr : ContinuousAt R T) (pr : 0<R T)
    (graphs : ∀ᶠ t in 𝓝[<] T, ∃r θ:ℝ→ℝ,ContDiff ℝ ∞ r ∧ ContDiff ℝ ∞ θ ∧
      (∀u,0≤deriv θ u) ∧ (∀u,θ (u+D.period)=θ u+A) ∧
      (∀u,|r (θ u)-1|+|deriv r (θ u)|≤1/2) ∧
      D.position t=materialPolarPosition (R t) r θ) :
    ∃U:Set ℝ,IsOpen U ∧ T∈U ∧ U⊆Ioi 0 ∧ Nonempty (MaterialPolarChart U D.period A D.position) := by
  have rpos : ∀ᶠ t in 𝓝[<] T,0<R t := (continuousAt_const.eventually_lt cr pr).filter_mono nhdsWithin_le_nhds
  apply forward_chart_across_endpoint D ht ha R cr pr
  · intro u
    filter_upwards [graphs,rpos] with t data rt
    obtain ⟨r,θ,sr,sθ,inc,_,small,rep⟩ := data
    rw [rep]
    exact material_chart_margin rt ((sθ.differentiable (by simp) u).hasDerivAt) (inc u)
      ((sr.differentiable (by simp) (θ u)).hasDerivAt) (small u)
  · apply Filter.Eventually.frequently
    filter_upwards [graphs,rpos] with t data rt
    obtain ⟨r,θ,_,sθ,_,shift,small,rep⟩ := data
    refine ⟨θ,sθ,shift,?_⟩
    intro u
    have rp : 0<r (θ u) := by linarith [small u,neg_le_abs (r (θ u)-1),abs_nonneg (deriv r (θ u))]
    rw [rep]
    change (R t) • ((r (θ u):ℂ)*axis (θ u)) =
      (‖(R t) • ((r (θ u):ℂ)*axis (θ u))‖:ℂ)*axis (θ u)
    rw [norm_smul,norm_mul,axis_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,
      Real.norm_eq_abs,abs_of_pos rt,abs_of_pos rp,Complex.real_smul,Complex.ofReal_mul,mul_assoc]

end LengthGrowth.RadialWiener
#print axioms LengthGrowth.RadialWiener.forward_chart_from_small_material_graphs
