import SolitonClassification.Limits.MassScale

/-! # Recover the half-turn mass from the actual number of inflections -/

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

theorem count_scale {u : ℕ → ℝ} {L : ℝ} (l : Tendsto u atTop (𝓝 L))
    (b : ∀ n, (p n).SupportLap (u n)) {k : ℕ} (i : 1≤k) (m : angleFrom W 0 L=k*π) :
    Tendsto (fun n => (waves (p n) (u n):ℝ)/(k*(p n).H)) atTop
      (𝓝 (massRatio (ratio Y))) := by
  have t := (a.measured tendsto_const_nhds l
    (Eventually.of_forall fun n => (b n).positive.le)).changes
  have r : 0<(k:ℝ) := by exact_mod_cast (show 0<k from i)
  have z := t.div_const (2*k)
  rw [frequency_scale (Profile.trace a) e i m,mul_div_cancel_left₀ _ (by positivity)] at z
  apply a.with_charts e l b
  intro φ o δ _d _m g
  apply (z.comp o.tendsto_atTop).congr
  intro n
  obtain ⟨j,h⟩ := (p (φ n)).runs (b _) (g n)
  simp only [Function.comp_apply,(read_waves h).2]
  have := (p (φ n)).Hp
  field_simp

theorem inflection_law {u : ℕ → ℝ} {L : ℝ} (l : Tendsto u atTop (𝓝 L))
    (b : ∀ n, (p n).SupportLap (u n)) (r : ∀ n, ¬(p n).TwoRoots) :
    Tendsto (fun n => measuredAngle (p n) (u n)) atTop (𝓝 (angle (ratio Y))) := by
  obtain ⟨k,σ,i,s,m,h,z,_⟩ := a.rotation_law e l b r
  have d := h.abs
  rw [abs_mul,abs_of_nonneg (by positivity : (0:ℝ)≤k*π),
    show |σ|=1 by rcases s.1 with rfl|rfl <;> simp,one_mul] at d
  have v := ((a.count_scale e l b i m).pow 2).mul z
  rw [mass_scale e.ratio_bounds.1] at v
  apply v.congr'
  filter_upwards [read_turns d] with n y
  simp only [measuredAngle,y,scaledError]
  have t := (p n).Hp
  have r₀ : 0<(k:ℝ) := by exact_mod_cast (show 0<k from i)
  field_simp

end Convergence

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Convergence.count_scale
#print axioms ClosedSimilarity.Limits.Convergence.inflection_law
