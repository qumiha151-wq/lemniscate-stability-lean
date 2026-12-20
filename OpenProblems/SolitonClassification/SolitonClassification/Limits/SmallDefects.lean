import SolitonClassification.Limits.BothSections

/-! # Both force defects vanish after division by the square of the small parameter -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Selected
namespace Profile
variable (p : Profile)

theorem scaled_defects {δ : ℝ} (d : 0<δ) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ p : Profile, δ≤p.minimumStress →
      |p.H^2*(p.a-1)|≤C*Real.exp (-c*p.H) ∧ |p.H^2*p.b|≤C*Real.exp (-c*p.H) := by
  obtain ⟨c,C,i,j,f⟩ := circuit_exponential_pitch d
  refine ⟨c/2,C*(8/c^2),by positivity,by positivity,fun p b => ?_⟩
  have k := (f p.circuit (by rw [p.circuit_min];exact b)).2
  rw [p.mark,p.param.2] at k
  have h : |p.H^2*p.b|≤C*(8/c^2)*Real.exp (-(c/2)*p.H) := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    apply (mul_le_mul_of_nonneg_left k (sq_nonneg _)).trans
    rw [mul_left_comm,mul_assoc C]
    exact mul_le_mul_of_nonneg_left (Physical.absorb_square i p.Hp) j.le
  exact ⟨(by
    apply le_trans _ h
    rw [abs_mul,abs_mul]
    exact mul_le_mul_of_nonneg_left (Physical.defect p.circuit) (abs_nonneg _)),h⟩

theorem perturbation_limit {p : ℕ → Profile} {δ : ℝ} (d : 0<δ)
    (b : ∀ n, δ≤(p n).minimumStress) (h : Tendsto (fun n => (p n).H) atTop atTop) :
    Tendsto (fun n => (p n).perturbation) atTop (𝓝 0) := by
  obtain ⟨c,C,i,_,a⟩ := scaled_defects d
  have e := (Real.tendsto_exp_atBot.comp
    (h.const_mul_atTop_of_neg (neg_lt_zero.mpr i))).const_mul C
  rw [mul_zero] at e
  have w (f : ℕ → ℝ) (g : ∀ n, |f n|≤C*Real.exp (-c*(p n).H)) :
      Tendsto f atTop (𝓝 0) :=
    (tendsto_zero_iff_abs_tendsto_zero _).mpr (squeeze_zero (fun _ => abs_nonneg _) g e)
  exact (tendsto_inv_atTop_zero.comp h).prodMk_nhds
    ((w _ (fun n => (a _ (b n)).1)).prodMk_nhds (w _ (fun n => (a _ (b n)).2)))

end Profile

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Profile.scaled_defects
#print axioms ClosedSimilarity.Limits.Profile.perturbation_limit
