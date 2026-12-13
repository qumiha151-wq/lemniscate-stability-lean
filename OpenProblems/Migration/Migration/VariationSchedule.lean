import Migration.VariationScheduleBase
import Migration.VariationRestart
import Migration.QuarterTraceJets

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
namespace MigrationGeometry.RestartDuhamel.AngleRecovery
open PhysicalModes
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

private theorem jetEn_cap {f : ℝ → ℝ} (sf : ContDiff ℝ ∞ f) (j : ℕ)
    {B : ℝ} (cap : ∀ x, |iteratedDeriv j f x| ≤ B) : jetEn j f ≤ period * B^2 := by
  have h := intervalIntegral.integral_mono_on (μ:=volume) period_pos.le
    (f:=fun x => (iteratedDeriv j f x)^2) (g:=fun _ => B^2)
    (((smooth_jet sf j).pow 2).intervalIntegrable ..) (intervalIntegrable_const)
    (fun x _ => by simpa using pow_le_pow_left₀ (abs_nonneg _) (cap x) 2)
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at h
  exact h

/-- The weighted spectral norm controls the energy needed by the comparison
estimate, including the second derivative. -/
theorem phaseEnergy_data {f g : ℝ → ℝ}
    (pf : Function.Periodic f period) (sf : ContDiff ℝ ∞ f)
    (pg : Function.Periodic g period) (sg : ContDiff ℝ ∞ g) :
    phaseEnergy (f-g) ≤ 2*period*‖realData f pf sf-realData g pg sg‖^2 := by
  let d := realData f pf sf-realData g pg sg
  let t : Icc (0:ℝ) 1 := ⟨0,le_rfl,zero_le_one⟩
  let x := heat 1 d
  have sx : ‖x‖ ≤ ‖d‖ := heat_norm 1 d
  have sub : ContDiff ℝ ∞ (f-g) := sf.sub sg
  have per : Function.Periodic (f-g) period := pf.sub pg
  have eq : AngularReality.reconstructedAngle x t = fun y => ((f-g) y:ℂ) := by
    symm
    apply Field.angle_of_weighted_coeff _ _ _ (Complex.continuous_ofReal.comp sub.continuous)
      (fun y => congrArg Complex.ofReal (per y))
    intro n
    have start : x n t = d n := by
      change (Real.exp (-(0:ℝ)*(n:ℝ)^4):ℂ)*d n = d n
      simp
    rw [start]
    change realData f pf sf n - realData g pg sg n =
      (1+(n:ℝ)^2) • coeff (fun y => ((f-g) y:ℂ)) n
    rw [realData_apply,realData_apply,←smul_sub]
    simp only [Pi.sub_apply,Complex.ofReal_sub]
    rw [coeff_sub (f:=fun y => (f y:ℂ)) (g:=fun y => (g y:ℂ))
      (Complex.continuous_ofReal.comp sf.continuous)
      (Complex.continuous_ofReal.comp sg.continuous)]
  have zero : jetEn 0 (f-g) ≤ period * ‖d‖^2 := by
    apply jetEn_cap sub
    intro y
    have m : ‖Field.angleSpectrum x‖ ≤ ‖x‖ := by
      unfold Field.angleSpectrum
      apply multiplier_bound
    have h := (Quarter.field_bound (Field.angleSpectrum x) t y).trans (m.trans sx)
    rw [Field.angle_field,eq,Complex.norm_real,Real.norm_eq_abs] at h
    rw [iteratedDeriv_zero]
    exact h
  have two : jetEn 2 (f-g) ≤ period * ‖d‖^2 := by
    have e := (spectral_first_two x t (f-g) (sub.of_le (by decide)) eq).2
    apply jetEn_cap sub
    intro y
    have m : ‖Field.secondRate x‖ ≤ ‖x‖ := multiplier_bound secondSymbol secondSmall x
    have h := (Quarter.field_bound (Field.secondRate x) t y).trans (m.trans sx)
    rw [e,Complex.norm_real,Real.norm_eq_abs] at h
    exact h
  calc
    _ ≤ period * ‖d‖^2 + period * ‖d‖^2 := add_le_add zero two
    _ = 2*period*‖d‖^2 := by ring

/-- The same common interval and clock control hold on a spectral ball. -/
theorem PhasePath.schedule {H : ℝ} {θ : ℝ → ℝ → ℝ} (p : PhasePath H θ)
    (hH : 0 < H) {r ε₀ : ℝ} (hr : 0 < r) (he : 0 < ε₀) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {s : ℝ} {f : ℝ → ℝ} (pf : Function.Periodic f period)
      (sf : ContDiff ℝ ∞ f), ClosedAngle s f → 0 < s → |s-r| < ε →
      ‖realData f pf sf-p.datum 0‖ < ε → ∃ ψ, PhasePath H ψ ∧ ψ 0 = f ∧
        |runTime s ψ H-runTime r θ H| < ε₀ := by
  obtain ⟨δ,hδ,launch⟩ := p.schedule_energy hH hr he
  have hp := period_pos
  refine ⟨min δ (Real.sqrt (δ/(2*period))),by positivity,?_⟩
  intro s f pf sf cl hs ds df
  apply launch pf sf cl hs (lt_min_iff.mp ds).1
  apply (phaseEnergy_data pf sf (p.periodic 0) (p.smooth 0)).trans_lt
  rw [mul_comm,← lt_div_iff₀ (show 0 < 2*period by positivity)]
  exact (Real.lt_sqrt (norm_nonneg _)).mp (lt_min_iff.mp df).2

end MigrationGeometry.RestartDuhamel.AngleRecovery
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.phaseEnergy_data
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.PhasePath.schedule
