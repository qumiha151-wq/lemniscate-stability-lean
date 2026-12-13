import Migration.ContinuationLength
import Migration.ContinuationSecond
import Migration.ContinuationUniform
import Migration.ContinuationSpectrum

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery
open PhysicalModes
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false


open GeometricRate

/-- The phase and the constant speed determine the initial tangent integral. -/
def ClosedAngle (r : ℝ) (f : ℝ → ℝ) :=
  (∫ x in (0:ℝ)..period, (r:ℂ) * direction (f x)) = 0

private theorem data_equal {f g : ℝ → ℝ}
    {pf : Function.Periodic f period} {sf : ContDiff ℝ ∞ f}
    {pg : Function.Periodic g period} {sg : ContDiff ℝ ∞ g}
    (e : f=g) : realData f pf sf = realData g pg sg := by subst g; rfl

/-- The same two bounds work for every continuation from this initial
immersion, so the choice of the next interval does not depend on the history. -/
theorem uniform_restart {f : ℝ → ℝ} (per : Function.Periodic f period)
    (sm : ContDiff ℝ ∞ f) {r T : ℝ} (hr : 0<r) (cl : ClosedAngle r f) (ht : 0<T) :
    ∃ H δ : ℝ, 0<H ∧ 0<δ ∧
      ∀ (h : ℝ) (θ : ℝ → ℝ → ℝ), 0 < h → PhasePath h θ → θ 0=f → runTime r θ h<T →
        h ≤ H ∧ ∃ ψ : ℝ → ℝ → ℝ, PhasePath δ ψ ∧ ψ 0=θ h := by
  let E := 1 + jetEn 1 f/r
  have ep : 0 < E := by have := jetEn_nonneg 1 f; unfold E; positivity
  have init : jetEn 1 f ≤ E*r := by
    unfold E
    rw [add_mul,div_mul_cancel₀ _ hr.ne',one_mul]
    linarith
  let m := 1/(period*E)
  have mp : 0 < m := one_div_pos.mpr (mul_pos period_pos ep)
  let H := T/m^4
  have hp : 0<H := by unfold H; positivity
  let B := max 1 (E*(r+(E^3/period)*T))
  let K := max B (max (jetEn 2 f) (1024*B^7))
  have hb : 1≤B := le_max_left ..
  have bk : B≤K := le_max_left ..
  have hk := hb.trans bk
  let D := ‖realData f per sm‖ + spectrumCost K H
  have hd : 0 ≤ D := add_nonneg (norm_nonneg _) (spectrumCost_nonneg hk hp.le)
  obtain ⟨δ,hδ,next⟩ := uniform_launch hd
  refine ⟨H,δ,hp,hδ,?_⟩
  intro h θ hh p start endTime
  have b : jetEn 1 (θ 0) ≤ E*r := by rw [start]; exact init
  have z : (∫ x in (0:ℝ)..period, density (radiusFromPhase r θ) θ 0 x) = 0 := by
    simp only [density,metric_launch,start]
    exact cl
  have exit : h ≤ H := (le_div_iff₀ (pow_pos mp 4)).mpr
    ((p.clock_lower hr ep b z (t:=h) ⟨hh.le,le_rfl⟩).trans endTime.le)
  have first (t : ℝ) (it : t ∈ Icc 0 h) : jetEn 1 (θ t) ≤ B := by
    have u := (p.clock_mono r it.2).trans endTime.le
    apply (p.bending_bound hr b it).trans
    apply le_trans _ (le_max_right (1:ℝ) _)
    exact mul_le_mul_of_nonneg_left ((p.radius_upper hr b it).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left u
        (div_nonneg (pow_nonneg ep.le 3) period_pos.le)) r)) ep.le
  have bounds (t : ℝ) (it : t ∈ Icc 0 h) :
      jetEn 1 (θ t) ≤ K ∧ jetEn 2 (θ t) ≤ K := by
    have a := p.second_bound hb first it
    rw [start] at a
    exact ⟨(first t it).trans bk,a.trans (le_max_right ..)⟩
  refine ⟨exit,next (θ h) (p.periodic h) (p.smooth h) ?_⟩
  have d := p.spectral_bound hk bounds (t:=h) ⟨hh.le,le_rfl⟩
  rw [data_equal (pg:=per) (sg:=sm) start] at d
  apply d.trans
  unfold D spectrumCost
  exact add_le_add le_rfl (add_le_add
    (mul_le_mul_of_nonneg_right exit (forcingCost_nonneg hk)) le_rfl)

end MigrationGeometry.RestartDuhamel.AngleRecovery
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.uniform_restart
