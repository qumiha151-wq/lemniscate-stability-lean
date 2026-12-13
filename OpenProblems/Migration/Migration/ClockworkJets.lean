import Migration.ClockworkRegular
import Migration.ClockworkLength

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
open Flow GeometricRate
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

/-- Successive arclength derivatives of curvature in the native gauge. -/
private def curvJet : ℕ → (ℝ → ℂ) → ℝ → ℝ
  | 0, Y => curvature Y
  | n+1, Y => arcDerivative Y (curvJet n Y)

private theorem native_jet {H r : ℝ} {θ : ℝ → ℝ → ℝ}
    (p : PhasePath H θ) (hr : 0 < r) (b : ℂ) (u : ℝ) (n : ℕ) :
    curvJet n (nativeX b r θ u) =
      fun x => iteratedDeriv (n+1) (θ u) x / radiusFromPhase r θ u ^ (n+1) := by
  induction n with
  | zero =>
    funext x
    simp only [curvJet, Evolution.native_curvature p hr, zero_add, pow_one]
  | succ n ih =>
    funext x
    rw [curvJet, ih, arcDerivative, uniform_native p hr,
      ((diff_jet (p.smooth u) (n+1) x).div_const (radiusFromPhase r θ u ^ (n+1))).deriv,
      smul_eq_mul, pow_succ _ (n+1)]
    ring

/-- A local common clock gives a continuous reading of every spatial jet,
including at the launch boundary. -/
private theorem orbit_jet_cont (P : Panel) (n : ℕ) :
    Continuous (fun z : (ℝ × ℝ) × ℝ =>
      curvJet n (P.orbit z.1.1 (max z.1.2 0)) z.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  let T := max p.1.2 0 + 1
  have ht : 0 < T := lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
  obtain ⟨w,H,θ,sw,near,hH,paths,start,later⟩ :=
    common_launch P.run.data.phase P.run.data.scale P.run.data.pos
      P.run.data.periodic_phase P.run.data.periodic_curve P.run.data.velocity p.1.1 ht
  have initial : ContDiff ℝ ∞ (fun z : Plane => θ z.1 0 z.2) := by
    simp only [start]
    exact P.run.data.phase.comp ((sw.comp contDiff_fst).prodMk contDiff_snd)
  let r := P.run.r ∘ w
  have sr : ContDiff ℝ ∞ r := P.run.data.scale.comp sw
  have hr (a : ℝ) : 0 < r a := P.run.data.pos (w a)
  obtain ⟨c,sc,inv⟩ := continuous_clock hH paths hr later (runTime_smooth hH.le paths initial sr)
  let U := {z : (ℝ × ℝ) × ℝ | max z.1.2 0 < T ∧ w z.1.1 = z.1.1}
  have hu : U ∈ 𝓝 p := by
    have bound : ∀ᶠ z : (ℝ × ℝ) × ℝ in 𝓝 p, max z.1.2 0 < T :=
      (continuousAt_fst.snd.max continuousAt_const).eventually (gt_mem_nhds (lt_add_one _))
    exact bound.and (continuousAt_fst.fst.eventually near)
  have mem (z : U) : max z.1.1.2 0 ∈ Ico 0 T := ⟨le_max_right _ _, z.2.1⟩
  let u : U → Icc (0:ℝ) H :=
    fun z => ⟨c z.1.1.1 (max z.1.1.2 0), (inv z.1.1.1 _ (mem z)).1⟩
  have cu : Continuous u := by
    have ct : Continuous (fun z : U => c z.1.1.1 (max z.1.1.2 0)) :=
      sc.comp_continuous
        (continuous_subtype_val.fst.fst.prodMk (continuous_subtype_val.fst.snd.max continuous_const))
        (fun z => ⟨mem_univ _,mem z⟩)
    exact ct.subtype_mk _
  have inp : Continuous (fun z : U => ((z.1.1.1,z.1.2),u z)) :=
    (continuous_subtype_val.fst.fst.prodMk continuous_subtype_val.snd).prodMk cu
  have jets := family_jets hH.le paths initial 0
  have num := (jets.jetX (n+1)).regular.continuous_joint.comp inp
  have den := (jets.radius sr).regular.continuous_joint.comp inp
  refine ContinuousOn.continuousAt (s := U) ?_ hu
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply (num.div (den.pow (n+1))
    (fun z => pow_ne_zero _ (metric_positive (hr z.1.1.1) (θ z.1.1.1) (u z)).ne')).congr
  intro z
  have eq := (P.run.flows.orbits (w z.1.1.1)).realize hH (paths z.1.1.1)
    (start z.1.1.1) _ (u z).2
  have clock : runTime (P.run.r (w z.1.1.1)) (θ z.1.1.1) (u z) = max z.1.1.2 0 :=
    (inv z.1.1.1 _ (mem z)).2
  rw [clock] at eq
  change iteratedDeriv (n+1) (θ z.1.1.1 (u z)) z.1.2 /
    radiusFromPhase (r z.1.1.1) (θ z.1.1.1) (u z) ^ (n+1) =
    curvJet n (P.orbit z.1.1.1 (max z.1.1.2 0)) z.1.2
  have same : P.orbit z.1.1.1 = (P.run.B (w z.1.1.1)).position := by
    rw [z.2.2]; rfl
  rw [same, eq]
  exact (congrFun (native_jet (paths z.1.1.1)
    (P.run.data.pos (w z.1.1.1)) _ (u z) n) z.1.2).symm

theorem orbit_curvature_cont (P : Panel) :
    Continuous (fun z : (ℝ × ℝ) × ℝ => curvature (P.orbit z.1.1 (max z.1.2 0)) z.2) :=
  orbit_jet_cont P 0

theorem orbit_gradient_cont (P : Panel) :
    Continuous (fun z : (ℝ × ℝ) × ℝ => curvatureGradient (P.orbit z.1.1 (max z.1.2 0)) z.2) :=
  orbit_jet_cont P 1

theorem orbit_second_cont (P : Panel) :
    Continuous (fun z : (ℝ × ℝ) × ℝ => curvatureSecond (P.orbit z.1.1 (max z.1.2 0)) z.2) :=
  orbit_jet_cont P 2

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.orbit_curvature_cont
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.orbit_gradient_cont
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.orbit_second_cont
