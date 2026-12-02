import SolitonClassification.StripBoundaryCharts
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

noncomputable section
open Complex Set Filter Metric
open scoped Topology
namespace ClosedSimilarity.CurvatureStrip

/-- On a convex one-sided open domain, a meromorphic germ whose square
matches the known holomorphic square determines one of the two signs. -/
theorem meromorphic_germ_of_squared_match {U : Set ℂ} {w : ℂ} {K f : ℂ → ℂ}
    (op : IsOpen U) (cv : Convex ℝ U) (outside : w∉U) (af : AnalyticOnNhd ℂ f U)
    (mk : MeromorphicAt K w)
    (square : ∀ᶠ z in 𝓝[U] w, K z^2=f z^2) :
    ∃ g : ℂ → ℂ, MeromorphicAt g w ∧ g =ᶠ[𝓝[U] w] f := by
  obtain ⟨d,dp,localInfo⟩ := Metric.eventually_nhds_iff_ball.mp
    ((eventually_nhdsWithin_iff.mp mk.eventually_analyticAt).and (eventually_nhdsWithin_iff.mp square))
  let V := ball w d ∩ U
  have openV : IsOpen V := isOpen_ball.inter op
  have pre : IsPreconnected V := ((convex_ball w d).inter cv).isPreconnected
  have ak : AnalyticOnNhd ℂ K V := fun z hz =>
    (localInfo z hz.1).1 (by intro eq; exact outside (eq ▸ hz.2))
  have av : AnalyticOnNhd ℂ f V := af.mono inter_subset_right
  have nb : ∀ᶠ z in 𝓝[U] w, z∈V :=
    (Filter.Eventually.filter_mono nhdsWithin_le_nhds (ball_mem_nhds w dp :
      ∀ᶠ z in 𝓝 w, z∈ball w d)).and eventually_mem_nhdsWithin
  by_cases nonempty : V.Nonempty
  · obtain ⟨x,hx⟩ := nonempty
    have near : ∀ᶠ z in 𝓝[≠] x, z∈V := Filter.Eventually.filter_mono nhdsWithin_le_nhds (openV.mem_nhds hx)
    have disj : ∀ᶠ z in 𝓝[≠] x, K z=f z ∨ -K z=f z := by
      filter_upwards [near] with z hz
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((localInfo z hz.1).2 hz.2) with h|h
      · exact Or.inl h
      · exact Or.inr (by simp [h])
    rcases frequently_or_distrib.mp disj.frequently with a|b
    · have eq := ak.eqOn_of_preconnected_of_frequently_eq av pre hx a
      exact ⟨K,mk,nb.mono (fun _ hz => eq hz)⟩
    · have nk : AnalyticOnNhd ℂ (fun z => -K z) V := fun z hz => (ak z hz).neg
      have eq := nk.eqOn_of_preconnected_of_frequently_eq av pre hx b
      exact ⟨fun z => -K z,mk.neg,nb.mono (fun _ hz => eq hz)⟩
  · exact ⟨K,mk,nb.mono (fun z hz => (nonempty ⟨z,hz⟩).elim)⟩

/-- At a pole of a normalized velocity projection the inverse vanishes
holomorphically. A local square root then recovers meromorphic curvature
from the differentiated projection identity. -/
theorem curvature_germ_at_projection_pole {U : Set ℂ} {w : ℂ} {G f : ℂ → ℂ}
    (op : IsOpen U) (cv : Convex ℝ U) (outside : w∉U) (af : AnalyticOnNhd ℂ f U)
    (nf : MeromorphicNFAt G w) (pole : ¬AnalyticAt ℂ G w)
    (law : ∀ z∈U, AnalyticAt ℂ G z → (deriv G z)^2=f z^2*(1-G z^2)) :
    ∃ g : ℂ → ℂ, MeromorphicAt g w ∧ g =ᶠ[𝓝[U] w] f := by
  obtain ⟨mg,neg,zero⟩ := (meromorphicNFAt_iff_analyticAt_or.mp nf).resolve_left pole
  let J := G⁻¹
  have aj : AnalyticAt ℂ J w := by
    apply nf.inv.meromorphicOrderAt_nonneg_iff_analyticAt.mp
    rw [meromorphicOrderAt_inv]
    cases h : meromorphicOrderAt G w with
    | top => simp [h] at neg
    | coe n =>
      have hn : n < 0 := by exact_mod_cast (h ▸ neg : (n : WithTop ℤ) < 0)
      exact_mod_cast (neg_nonneg.mpr hn.le)
  let H := fun z => 1-(J z)^2
  have ah : AnalyticAt ℂ H w := analyticAt_const.sub (aj.pow 2)
  have one : H w=1 := by simp [H,J,zero]
  let S := fun z => exp (Complex.log (H z)/2)
  have aS : AnalyticAt ℂ S w := ((ah.clog (by rw [one]; simp)).div_const).cexp
  have sqS : ∀ᶠ z in 𝓝 w, S z^2 = H z := by
    filter_upwards [ah.continuousAt.eventually_ne (show H w ≠ 0 by rw [one]; norm_num)] with z hn
    dsimp [S]
    rw [sq,←Complex.exp_add,show Complex.log (H z)/2+Complex.log (H z)/2=Complex.log (H z) by ring,
      Complex.exp_log hn]
  let K := fun z => I * deriv G z / G z / S z
  have mI : MeromorphicAt (fun _ : ℂ => I) w := analyticAt_const.meromorphicAt
  have mk : MeromorphicAt K w := ((mI.mul mg.deriv).div mg).div aS.meromorphicAt
  apply meromorphic_germ_of_squared_match op cv outside af mk
  have sub : U ⊆ {w}ᶜ := fun z hz eq => outside (eq ▸ hz)
  have analytic := mg.eventually_analyticAt.filter_mono (nhdsWithin_mono w sub)
  have gn := (meromorphicOrderAt_ne_top_iff_eventually_ne_zero mg).mp
    (neg.trans_le (show (0:WithTop ℤ)≤⊤ from le_top)).ne
  filter_upwards [Filter.Eventually.filter_mono (nhdsWithin_mono w sub) gn,
    Filter.Eventually.filter_mono nhdsWithin_le_nhds sqS, analytic, eventually_mem_nhdsWithin]
    with z nonzero sqz az hz
  have sn : S z ≠ 0 := Complex.exp_ne_zero _
  have h := law z hz az
  have js : S z^2 *(G z)^2 = G z^2-1 := by
    rw [sqz]
    dsimp [H,J]
    field_simp
  dsimp [K]
  field_simp [sn,nonzero]
  linear_combination (deriv G z)^2*Complex.I_sq - h - f z^2*js

end ClosedSimilarity.CurvatureStrip
#print axioms ClosedSimilarity.CurvatureStrip.curvature_germ_at_projection_pole
