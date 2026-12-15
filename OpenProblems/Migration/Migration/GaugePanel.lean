import Migration.GaugeLaunch

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
open PhysicalModes GeometricRate Flow ProjectedAngle Evolution HeightWeight HeatBudget
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

open Square
variable {D : Panel} {s r : ℝ}

theorem gauge (hs : s ∈ Icc 0 D.S) (tiny : ‖centreDir D.f s‖ ≤ 1/10^18) :
    Gauge (D.f s) (D.run.L s) (centreDir D.f s) (D.run.r s / D.ρ s) := by
  have p := D.run.data
  refine ⟨D.sf.comp (contDiff_const.prodMk contDiff_id),tiny,p.zero s,?_,?_⟩
  · simpa only [zero_add,p.zero] using p.shift s 0
  · intro x
    apply (p.slope s x).congr_deriv
    change D.run.r s / (D.ρ (D.run.χ s) *
      ‖direction (D.f (D.run.χ s) (D.run.L s x))-centreDir D.f (D.run.χ s)‖) = _
    rw [D.same hs,div_div]

theorem phase_eq (hs : s ∈ Icc 0 D.S) :
    D.initialPhase s = (corrected (centreDir D.f s) ∘ D.f s) ∘ D.run.L s := by
  change (corrected (centreDir D.f (D.run.χ s)) ∘ D.f (D.run.χ s)) ∘ D.run.L s = _
  rw [D.same hs]

def profile (D : Panel) (r s x : ℝ) := iteratedDeriv 1 (D.f s) x / r

theorem continuous_profile (D : Panel) (r : ℝ) :
    Continuous (Function.uncurry (D.profile r)) :=
  (smooth_family_jet D.sf 1).continuous.div_const r

theorem initial_shift (hs : s ∈ Icc 0 D.S) (tiny : ‖centreDir D.f s‖ ≤ 1/10^18)
    (rl : 1 ≤ r) (ru : r ≤ 263) (t : Template r (D.f s)) :
    Shifted (fun x => iteratedDeriv 1 (D.initialPhase s) x / r) (D.profile r s) (2/10^6) := by
  have rp := zero_lt_one.trans_le rl
  have periodic : Function.Periodic (D.initialPhase s) period := D.run.data.periodic_phase s
  have p := (periodic_jet periodic 1).sub (periodic_jet (D.pf s) 1)
  refine ⟨0,fun x => ?_⟩
  simp only [profile,add_zero,← sub_div,abs_div,abs_of_pos rp,div_le_iff₀ rp]
  refine (circle_bound _ p (c:=4/10^12) ?_ x).trans (by linarith only [rl])
  intro y hy
  rw [Pi.sub_apply,phase_eq hs]
  exact (gauge hs tiny).first rp ru t hy

theorem projected_third (hs : s ∈ Icc 0 D.S) (tiny : ‖centreDir D.f s‖ ≤ 1/10^18)
    (rp : 0 < r) (t : Template r (D.f s))
    (margin : ∀ x, |rootJet r (D.f s) 3 x| ≤ 3-1/10^14) (x : ℝ) :
    |iteratedDeriv 3 (D.initialPhase s) x| ≤ 3*r^3 := by
  have e : |rootJet r (D.initialPhase s) 3 x-rootJet r (D.f s) 3 (D.run.L s x)| ≤ 1/10^14 := by
    rw [phase_eq hs]
    exact (gauge hs tiny).third rp t x
  have u := abs_sub_abs_le_abs_sub (rootJet r (D.initialPhase s) 3 x)
    (rootJet r (D.f s) 3 (D.run.L s x))
  have b : |rootJet r (D.initialPhase s) 3 x| ≤ 3 := by
    linarith only [u,e,margin (D.run.L s x)]
  rwa [rootJet,abs_div,abs_of_pos (pow_pos rp 3),div_le_iff₀ (pow_pos rp 3)] at b

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.gauge
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.phase_eq
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.continuous_profile
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.initial_shift
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.projected_third
