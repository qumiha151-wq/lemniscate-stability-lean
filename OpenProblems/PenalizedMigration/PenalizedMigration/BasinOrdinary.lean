import PenalizedMigration.BasinMatch

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.RestartDuhamel.Charge.Basin
open PhysicalModes AngularReality AngleRecovery Parametric GeometricRate
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

open Flow
namespace Four

variable {γ y : ℝ → ℂ} {r ε d : ℝ} {f : ℝ → ℝ}

/-- The intrinsic ball contains an ordinary open C⁴ ball of maps. Only
smoothness and periodicity of the competing maps are assumed. -/
theorem inside (c : Chart γ r f) (hd : 0<d) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ y, Within γ ε y → Close γ r d y := by
  obtain ⟨a,ha,test⟩ := profile_window c hd
  have smooth := smooth_unit (c.loop.regular 0)
  obtain ⟨b,hb,dir⟩ := Metric.continuousAt_iff.mp smooth.continuousAt d hd
  have hp := period_pos
  let e := min d (min (r/2) (min b (min a (a/period))))
  have he : 0<e := lt_min hd (lt_min (half_pos c.1) (lt_min hb (lt_min ha (div_pos ha hp))))
  refine ⟨e/2,half_pos he,?_⟩
  intro z n
  obtain ⟨v,q⟩ := lt_min_iff.mp (show e/2 < min d (min (r/2) (min b (min a (a/period)))) from
    half_lt_self he)
  obtain ⟨w,q'⟩ := lt_min_iff.mp q
  obtain ⟨l,q''⟩ := lt_min_iff.mp q'
  obtain ⟨m,k⟩ := lt_min_iff.mp q''
  have p := lifted_loop c n (by linarith)
  refine ⟨p,?_,(scale_bound c n).trans_lt v,?_,test _ _ n p m ((lt_div_iff₀ hp).mp k)⟩
  · simpa only [iteratedDeriv_zero] using (n.bound 0 (by decide) 0).trans v
  · exact dir ((n.velocity 0).trans l)

theorem centred (c : Chart γ r f) (pos : 0 < ε) : Within γ ε γ :=
  ⟨c.loop.smooth,c.2.1,fun _ _ _ => by simpa using pos⟩

/-- Simultaneous stability of the initial curve and the coefficient.
The constants need not be recomputed when the physical scale changes. -/
theorem open_ball (c : Chart γ r f) (s : Stable γ r) :
    ∃ ε : ℝ, 0 < ε ∧ Within γ ε γ ∧
      (∀ y, Within γ ε y → Migrates y 0) ∧
      (∀ B : ℝ, 0≤B → ∃ h : ℝ, 0<h ∧ ∀ y, Within γ ε y →
        ∀ a lam : ℝ, 0<a → a<h → |lam| ≤ B → Migrates (fun x => (a:ℂ)*y x) lam) := by
  obtain ⟨δ,pos,rad,scl⟩ := geometric c s
  obtain ⟨e,he,tube⟩ := inside c pos
  refine ⟨e,he,centred c he,fun _ q => rad.free pos (tube _ q),?_⟩
  intro B hB
  obtain ⟨h,hh,w⟩ := scl B hB
  exact ⟨h,hh,fun _ q => w _ (tube _ q)⟩

end Four

end MigrationGeometry.RestartDuhamel.Charge.Basin
#print axioms MigrationGeometry.RestartDuhamel.Charge.Basin.Four.inside
#print axioms MigrationGeometry.RestartDuhamel.Charge.Basin.Four.centred
#print axioms MigrationGeometry.RestartDuhamel.Charge.Basin.Four.open_ball
