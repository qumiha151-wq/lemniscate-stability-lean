import Migration.ContinuationStability
import Migration.ContinuationClocks

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery
open PhysicalModes
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false


def errorScale (B t : ℝ) (f g : ℝ → ℝ) := Real.sqrt (amp B t * phaseEnergy (f-g))
def logScale (B t r s e : ℝ) :=
  |Real.log r-Real.log s| + t*Real.sqrt (4*B^3*(2*e^2))/period

variable {h k : ℝ} {θ ψ : ℝ → ℝ → ℝ}

/-- Estimates valid throughout the common interval, including the final time. -/
theorem PhasePath.error_envelope (p : PhasePath h θ) (q : PhasePath k ψ)
    {r s : ℝ} (hr : 0<r) (hs : 0<s) {t R B : ℝ}
    (ht : t ∈ Icc 0 h) (ht' : t ∈ Icc 0 k) (hb : 1 ≤ B)
    (lr : ∀ u∈Icc 0 t, radiusFromPhase r θ u ≤ R)
    (ls : ∀ u∈Icc 0 t, radiusFromPhase s ψ u ≤ R)
    (hf : ∀ u∈Icc 0 t, jetEn 1 (θ u)+jetEn 2 (θ u) ≤ B)
    (hg : ∀ u∈Icc 0 t, jetEn 1 (ψ u)+jetEn 2 (ψ u) ≤ B) :
    let e := errorScale B t (θ 0) (ψ 0)
    let d := logScale B t r s e
    (∀ u∈Icc 0 t, phaseEnergy (θ u-ψ u) ≤ e^2) ∧
      (∀ u∈Icc 0 t, |radiusFromPhase r θ u-radiusFromPhase s ψ u| ≤ R*d) ∧
      |runTime r θ t-runTime s ψ t| ≤ t*(4*R^4*d) := by
  let e := errorScale B t (θ 0) (ψ 0)
  have sub (u : ℝ) (hu : u ∈ Icc 0 t) : Icc 0 u ⊆ Icc 0 t := Icc_subset_Icc le_rfl hu.2
  have en (u : ℝ) (hu : u ∈ Icc 0 t) : phaseEnergy (θ u-ψ u) ≤ e^2 := by
    have a := p.stability q (t:=u) ⟨hu.1,hu.2.trans ht.2⟩ ⟨hu.1,hu.2.trans ht'.2⟩ hb
      (fun x hx => hf x (sub u hu hx)) (fun x hx => hg x (sub u hu hx))
    have n := phaseEnergy_nonneg (θ 0-ψ 0)
    unfold e errorScale
    rw [Real.sq_sqrt (mul_nonneg (show 0 ≤ amp B t from (Real.exp_pos _).le) n)]
    exact a.trans (mul_le_mul_of_nonneg_right (amp_mono hb hu.2) n)
  have pair (u : ℝ) (hu : u ∈ Icc 0 t) :
      jetEn 1 (θ u-ψ u) + jetEn 2 (θ u-ψ u) ≤ 2*e^2 := by
    have pu : Function.Periodic (θ u-ψ u) period := fun y => by
      simp only [Pi.sub_apply,p.periodic u y,q.periodic u y]
    exact (phaseEnergy_controls ((p.smooth u).sub (q.smooth u)) pu).trans
      (mul_le_mul_of_nonneg_left (en u hu) (by norm_num))
  have metric (u : ℝ) (hu : u ∈ Icc 0 t) :
      |radiusFromPhase r θ u - radiusFromPhase s ψ u| ≤ R*logScale B t r s e := by
    have a := p.log_ratio_bound q hr hs hu.1 hb (fun x hx => hf x (sub u hu hx))
      (fun x hx => hg x (sub u hu hx)) (fun x hx => pair x (sub u hu hx))
    have b := metric_positive hr θ u
    apply (radius_diff_log b (metric_positive hs ψ u) (lr u hu) (ls u hu)).trans
    apply mul_le_mul_of_nonneg_left _ (b.le.trans (lr u hu))
    exact a.trans (add_le_add le_rfl (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hu.2 (Real.sqrt_nonneg _)) period_pos.le))
  exact ⟨en,metric,p.clock_diff q hr hs ht.1 lr ls metric⟩

theorem PhasePath.metric_ceiling (p : PhasePath h θ) {r E L T : ℝ}
    (hr : 0<r) (he : 0≤E) (hl : r ≤ L) (init : jetEn 1 (θ 0) ≤ E*r)
    {t : ℝ} (ht : t ∈ Icc 0 h) (endTime : runTime r θ t ≤ T) :
    ∀ u ∈ Icc 0 t, radiusFromPhase r θ u ≤ L+(E^3/period)*T := by
  intro u hu
  apply (p.radius_upper hr init (t:=u) ⟨hu.1,hu.2.trans ht.2⟩).trans
  exact add_le_add hl (mul_le_mul_of_nonneg_left ((p.clock_mono r hu.2).trans endTime)
    (div_nonneg (pow_nonneg he 3) period_pos.le))

end MigrationGeometry.RestartDuhamel.AngleRecovery
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.PhasePath.error_envelope
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.PhasePath.metric_ceiling
