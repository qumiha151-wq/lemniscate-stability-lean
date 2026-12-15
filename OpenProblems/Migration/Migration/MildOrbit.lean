import Migration.KernelFinal

open Set
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
open Flow GeometricRate
set_option backward.isDefEq.respectTransparency false

private theorem native_second {H r : ℝ} {θ : ℝ → ℝ → ℝ}
    (p : PhasePath H θ) (hr : 0 < r) (c : ℂ) (s x : ℝ) :
    curvatureSecond (nativeX c r θ s) x =
      iteratedDeriv 3 (θ s) x / radiusFromPhase r θ s ^ 3 := by
  have eq := native_force p hr c s x
  rw [force, Evolution.native_curvature p hr, normalRate, neg_neg, div_pow] at eq
  rw [eq_sub_of_add_eq eq]
  ring

/-- A single native trajectory represents the whole interval from
launch up to the given physical age, even when the age is zero. -/
theorem observe_native_start (P : Panel) (a : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ∃ (H : ℝ) (θ : ℝ → ℝ → ℝ) (b : ℝ), 0 < H ∧ PhasePath H θ ∧
      θ 0 = liftedPhase (centreDir (P.f ∘ P.run.χ)) (P.f ∘ P.run.χ) P.run.L a ∧
      b ∈ Icc 0 H ∧ runTime (P.run.r a) θ b = t ∧ ∀ s ∈ Icc 0 b,
      (∀ x, speed (P.orbit a (runTime (P.run.r a) θ s)) x = radiusFromPhase (P.run.r a) θ s) ∧
      (∀ x, curvature (P.orbit a (runTime (P.run.r a) θ s)) x =
        iteratedDeriv 1 (θ s) x / radiusFromPhase (P.run.r a) θ s) ∧
      (∀ x, curvatureSecond (P.orbit a (runTime (P.run.r a) θ s)) x =
        iteratedDeriv 3 (θ s) x / radiusFromPhase (P.run.r a) θ s ^ 3) := by
  obtain ⟨w,H,θ,_,near,hH,paths,start,later⟩ :=
    common_launch P.run.data.phase P.run.data.scale P.run.data.pos P.run.data.periodic_phase
      P.run.data.periodic_curve P.run.data.velocity a (T := t+1) (by positivity)
  have init := start a
  have reach := later a
  have eq : w a = a := near.eq_of_nhds
  rw [eq] at init reach
  have p := paths a
  obtain ⟨b,hb,read⟩ := intermediate_value_Icc hH.le (p.clock_cont (P.run.r a)).continuousOn
    (show t ∈ Icc (runTime (P.run.r a) (θ a) 0) (runTime (P.run.r a) (θ a) H) from
      ⟨by simpa using ht, ((lt_add_one t).trans reach).le⟩)
  refine ⟨H,θ a,b,hH,p,init,hb,read,?_⟩
  intro s hs
  have inside : s ∈ Icc 0 H := ⟨hs.1,hs.2.trans hb.2⟩
  rw [orbit, (P.run.flows.orbits a).realize hH p init s inside]
  have hr := P.run.data.pos a
  exact ⟨uniform_native p hr _ s, Evolution.native_curvature p hr _ s, native_second p hr _ s⟩

theorem observe_native (P : Panel) (a : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ∃ (H : ℝ) (θ : ℝ → ℝ → ℝ) (b : ℝ), 0 < H ∧ PhasePath H θ ∧
      b ∈ Icc 0 H ∧ runTime (P.run.r a) θ b = t ∧ ∀ s ∈ Icc 0 b,
      (∀ x, speed (P.orbit a (runTime (P.run.r a) θ s)) x = radiusFromPhase (P.run.r a) θ s) ∧
      (∀ x, curvature (P.orbit a (runTime (P.run.r a) θ s)) x =
        iteratedDeriv 1 (θ s) x / radiusFromPhase (P.run.r a) θ s) ∧
      (∀ x, curvatureSecond (P.orbit a (runTime (P.run.r a) θ s)) x =
        iteratedDeriv 3 (θ s) x / radiusFromPhase (P.run.r a) θ s ^ 3) := by
  obtain ⟨H,θ,b,h,p,_,rest⟩ := P.observe_native_start a ht
  exact ⟨H,θ,b,h,p,rest⟩

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.observe_native_start
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.observe_native
