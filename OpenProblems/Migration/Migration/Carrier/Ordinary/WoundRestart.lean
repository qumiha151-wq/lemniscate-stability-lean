import Migration.Carrier.Ordinary.WoundSpectrum

/-! # One restart time before each prescribed physical horizon -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Ordinary
open RestartDuhamel RestartDuhamel.PhysicalModes RestartDuhamel.AngleRecovery
  RestartDuhamel.GeometricRate
variable {h m t r s R D k E B T : ℝ} {j : ℕ} {x z : ℝ}
  {f g : ℝ → ℝ} {θ ψ : ℝ → ℝ → ℝ}


private theorem data_equal {f g : ℝ → ℝ}
    {pf : Function.Periodic f period} {sf : ContDiff ℝ ∞ f}
    {pg : Function.Periodic g period} {sg : ContDiff ℝ ∞ g}
    (e : f=g) : realData f pf sf = realData g pg sg := by subst g; rfl

/-- The same two bounds work for every continuation from this initial
immersion, so the choice of the next interval does not depend on the history. -/
theorem uniform_restart {f : ℝ → ℝ} (per : Function.Periodic f period)
    (sm : ContDiff ℝ ∞ f) {r T : ℝ} (hr : 0<r) (w : 1 ≤ |m|) (ht : 0<T) :
    ∃ H δ : ℝ, 0<H ∧ 0<δ ∧
      ∀ (h : ℝ) (θ : ℝ → ℝ → ℝ), 0 < h → Pathway h m θ → θ 0=f → runTime r (raised m θ) h<T →
        h ≤ H ∧ ∃ ψ : ℝ → ℝ → ℝ, Pathway δ m ψ ∧ ψ 0=θ h := by
  let E := 1 + jetEn 1 (angle m f)/r
  have ep : 0 < E := by have := jetEn_nonneg 1 (angle m f); unfold E; positivity
  have init : jetEn 1 (angle m f) ≤ E*r := by
    unfold E
    rw [add_mul,div_mul_cancel₀ _ hr.ne',one_mul]
    linarith
  let v := 1/E
  have mp : 0 < v := one_div_pos.mpr ep
  let H := T/v^4
  have hp : 0<H := by unfold H; positivity
  let U := E*(r+(E^3/period)*T)
  let B := max 1 (1+8*U+2*m^4)
  let K := max B (max (jetEn 2 f) (1024*B^7))
  have hb : 1≤B := le_max_left ..
  have bk : B≤K := le_max_left ..
  have hk := hb.trans bk
  let D := ‖realData f per sm‖ + spectrumCost K H
  have hd : 0 ≤ D := add_nonneg (norm_nonneg _) (spectrumCost_nonneg hk hp.le)
  obtain ⟨δ,hδ,next⟩ := launch m hd
  refine ⟨H,δ,hp,hδ,?_⟩
  intro h θ hh p start endTime
  have b : jetEn 1 (raised m θ 0) ≤ E*r := by rw [raised,start]; exact init
  have exit : h ≤ H := (le_div_iff₀ (pow_pos mp 4)).mpr
    ((p.clock_lower w hr ep b (t:=h) ⟨hh.le,le_rfl⟩).trans endTime.le)
  have first (t : ℝ) (it : t ∈ Icc 0 h) : allowance m (θ t) ≤ B := by
    have u := (p.clock_mono r it.2).trans endTime.le
    apply le_trans _ (le_max_right (1:ℝ) _)
    unfold allowance
    apply add_le_add_left
    apply add_le_add_right
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply (p.bending_bound hr b it).trans
    exact mul_le_mul_of_nonneg_left ((p.radius_upper w hr b it).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left u
        (div_nonneg (pow_nonneg ep.le 3) PhysicalModes.period_pos.le)) r)) ep.le
  have bounds (t : ℝ) (it : t ∈ Icc 0 h) :
      allowance m (θ t) ≤ K ∧ jetEn 2 (θ t) ≤ K := by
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

end Ordinary

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Ordinary.uniform_restart
