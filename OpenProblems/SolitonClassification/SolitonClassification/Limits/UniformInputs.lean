import SolitonClassification.Limits.NearOrbit

/-! # Uniform estimates on all moving phases, with no separation of the two states -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Phased

theorem data_bounds {r : ℕ → ℝ} {f g : ℕ → ℝ → State} {z : State}
    (hr : Tendsto r atTop atTop) (u : Near f z) (v : Near g z)
    {L : Input → State} (s : ∀ t, ContDiffAt ℝ 1 L (data 0 t,z)) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ n in atTop, ∀ x,
      ‖L (packed (r n) x (f n x))‖≤C ∧
      ‖L (packed (r n) x (f n x))-L (packed (r n) x (g n x))‖≤C*‖f n x-g n x‖ := by
  by_contra h
  push Not at h
  have b (k : ℕ) := h (k+1) (by positivity)
  choose n i a using fun k => ((b k).and_eventually (eventually_ge_atTop k)).exists
  choose x j using i
  have m : Tendsto n atTop atTop := tendsto_atTop_mono a tendsto_id
  obtain ⟨φ,t,o,p⟩ := data_subsequence (eps_limit (hr.comp m)) (fun k => phase (r (n k)) (x k))
  have q := m.comp o.tendsto_atTop
  have A := p.prodMk_nhds (u.sample q (x ∘ φ))
  have B := p.prodMk_nhds (v.sample q (x ∘ φ))
  obtain ⟨K,S,k,l⟩ := (s t).exists_lipschitzOnWith
  have d : Tendsto (fun j => (φ j:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (f:=fun j => (φ j:ℝ)) (fun _ => le_add_of_nonneg_right zero_le_one)
      (tendsto_natCast_atTop_atTop.comp o.tendsto_atTop)
  have G := (((s t).continuousAt.tendsto).comp A).norm
  obtain ⟨w,ha,hb,hc,hd,he⟩ := ((A.eventually k).and ((B.eventually k).and
    ((d.eventually (eventually_ge_atTop (K:ℝ))).and
    ((d.eventually_ge_atTop (‖L (data 0 t,z)‖+1)).and
      (G.eventually_lt_const (lt_add_one _)))))).exists
  have b := l.dist_le_mul _ ha _ hb
  rw [dist_eq_norm,Prod.dist_eq,dist_self,max_eq_right dist_nonneg,dist_eq_norm] at b
  exact (j (φ w) (he.le.trans hd)).not_ge (b.trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _)))

end Phased

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Phased.data_bounds
