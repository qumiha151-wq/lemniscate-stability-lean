import SolitonClassification.Limits.AngularEstimate

/-! # Simultaneous estimates along a converging sequence of elliptic support periods -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Selected
namespace Convergence
variable {p : ℕ → Profile} {Y W : ℝ → ℂ} (a : Convergence (fun n => (p n).slow) Y W)
    (e : Ellipse Y W) (g : ∀ n, (p n).circuit.slow.Chart)

include a e

theorem measured_estimate {u : ℕ → ℝ} {L δ ε : ℝ} (l : Tendsto u atTop (𝓝 L))
    (b : ∀ n, (p n).SupportLap (u n)) (r : ∀ n, ¬(p n).TwoRoots)
    (d : 0<δ) (m : ∀ n, δ≤(p n).minimumStress) (j : 0<ε) :
    ∀ᶠ n in atTop, Estimate (p n) (u n) ε := by
  obtain ⟨k,σ,i,s,y,h,z,_⟩ := a.rotation_law e l b r
  have v := h.abs
  rw [abs_mul,abs_of_nonneg (by positivity : (0:ℝ)≤k*π),
    show |σ|=1 by rcases s.1 with rfl|rfl <;> simp,one_mul] at v
  have c := measured_ratio e.ratio_bounds.1 (a.minimum_support_limit e l b)
  have o := difference_small j (a.count_scale e l b i y) ((mass_cont.tendsto _).comp c)
  have t := difference_small j z ((coefficient_cont e.ratio_bounds.1).tendsto.comp c)
  have q := difference_small j (a.inflection_law e l b r)
    ((angle_d e.ratio_bounds.1).continuousAt.tendsto.comp c)
  have p₀ := difference_small (lt_min j (by positivity : (0:ℝ)<π/2)) v tendsto_const_nhds
  obtain ⟨R,g⟩ := high_chart d
  filter_upwards [a.high.eventually (eventually_ge_atTop R),read_turns v,p₀,o,t,q]
    with n x w z₀ z₁ z₂ z₃
  have f := counted (b n) (Classical.choice (g _ x (m n)))
  refine ⟨f,w.symm ▸ i,?_,?_,?_,?_,z₃⟩
  · rw [miss,w];exact z₀.trans_le (min_le_right ..)
  · rw [miss,w];exact z₀.trans_le (min_le_left ..)
  · rw [massError,observedMass,w];exact z₁
  · rw [stressError,w];exact z₂

end Convergence

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Convergence.measured_estimate
