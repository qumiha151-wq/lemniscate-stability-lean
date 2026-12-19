import BernoulliFlow.StaticEstimate

/-! # An elementary time derivative for a moving inverse label -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace BernoulliFlow


namespace Evolution

open LengthGrowth LengthGrowth.ActualFlow LengthGrowth.ActualFlow.ForwardImmersion
open ClosedSimilarity ClosedSimilarity.Turning OneTurnFlow
open Contraction Entry
theorem mean_increment {f d : ℝ → ℝ} (h : ∀ x,HasDerivAt f (d x) x) (x y : ℝ) :
    ∃ c ∈ uIcc x y, f y-f x=d c*(y-x) := by
  rcases lt_trichotomy x y with p|rfl|p
  · obtain ⟨a,b,e⟩ := exists_hasDerivAt_eq_slope f d p (cont h).continuousOn (fun u _ => h u)
    rw [uIcc_of_le p.le]
    exact ⟨a,Ioo_subset_Icc_self b,((eq_div_iff (sub_ne_zero.mpr p.ne')).mp e).symm⟩
  · exact ⟨x,left_mem_uIcc,by ring⟩
  obtain ⟨a,b,e⟩ := exists_hasDerivAt_eq_slope f d p (cont h).continuousOn (fun u _ => h u)
  rw [uIcc_of_ge p.le]
  exact ⟨a,Ioo_subset_Icc_self b,by linarith only [(eq_div_iff (sub_ne_zero.mpr p.ne')).mp e]⟩

/-- The target value of the increasing map is fixed. -/
theorem inverse_time {f d : ℝ → ℝ → ℝ} {u : ℝ → ℝ} {t x w : ℝ}
    (h : ∀ᶠ s in 𝓝 t, ∀ y,HasDerivAt (f s) (d s y) y)
    (c : ContinuousAt (fun p : ℝ × ℝ => d p.1 p.2) (t,u t))
    (cu : ContinuousAt u t)
    (e : ∀ᶠ s in 𝓝 t, f s (u s)=x)
    (n : d t (u t) ≠ 0)
    (df : HasDerivAt (fun s => f s (u t)) w t) :
    HasDerivAt u (-w/d t (u t)) t := by
  have sel (s : ℝ) : ∃ z ∈ uIcc (u t) (u s),
      (∀ y,HasDerivAt (f s) (d s y) y) → f s (u s)-f s (u t)=d s z*(u s-u t) := by
    by_cases l : ∀ y,HasDerivAt (f s) (d s y) y
    · obtain ⟨a,b,g⟩ := mean_increment l (u t) (u s);exact ⟨a,b,fun _ => g⟩
    exact ⟨u t,left_mem_uIcc,fun v => (l v).elim⟩
  choose z hz q using sel
  have cz : Tendsto z (𝓝 t) (𝓝 (u t)) := by
    have l := (tendsto_const_nhds (x:=u t)).min cu.tendsto
    have r := (tendsto_const_nhds (x:=u t)).max cu.tendsto
    rw [min_self] at l;rw [max_self] at r
    exact l.squeeze r (fun s => (hz s).1) (fun s => (hz s).2)
  have cd : Tendsto (fun s => d s (z s)) (𝓝 t) (𝓝 (d t (u t))) :=
    c.tendsto.comp (tendsto_id.prodMk_nhds cz)
  rw [hasDerivAt_iff_tendsto_slope] at df ⊢
  apply (df.neg.div (cd.mono_left nhdsWithin_le_nhds) n).congr'
  apply eventually_nhdsWithin_of_eventually_nhds
  filter_upwards [h,e,cd.eventually_ne n] with s hs es ns
  simp only [Pi.div_apply,slope_def_field]
  have i := q s hs
  rw [es,←e.self_of_nhds] at i
  rw [←neg_div,neg_sub,i,mul_div_assoc, mul_div_cancel_left₀ _ ns]
end Evolution

end BernoulliFlow

#print axioms BernoulliFlow.Evolution.inverse_time
