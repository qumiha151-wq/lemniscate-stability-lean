import PenalizedMigration.ChargeJets

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.RestartDuhamel.Charge.Basin
open PhysicalModes AngularReality AngleRecovery Parametric GeometricRate
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

variable {h : ℝ} {A : ℝ → ℝ → ℝ → ℝ} {M : ℝ → ℝ → ℝ}

theorem uncharged (ca : Regular h (orbit A)) (cm : Regular h (scalarPath M))
    (ini : M 0 0 = 0)
    (law : ∀ t ∈ Ioo 0 h, HasDerivAt (M 0) (-2*M 0 t*drift (A 0 t) (M 0 t)) t)
    {t : ℝ} (ht : t ∈ Icc 0 h) : M 0 t = 0 := by
  let B := primitiveT (coeffMean A M) (0,0)
  have k := mean_jets (n:=0) (A:=A) (M:=M) ca cm
  have b : ContinuousOn B (Icc 0 h) := k.primitiveT.regular.continuous_time (0,0)
  let G := fun u => M 0 u * Real.exp (2*B u)
  have c : ContinuousOn G (Icc 0 h) :=
    (cm.continuous_time (0,0)).mul (continuousOn_const.mul b).rexp
  have d (u : ℝ) (hu : u ∈ Ioo 0 t) : HasDerivAt G 0 u := by
    have i : u ∈ Ioo 0 h := ⟨hu.1,hu.2.trans_le ht.2⟩
    have db : HasDerivAt B (drift (A 0 u) (M 0 u)) u :=
      k.regular.primitiveT_rate (0,0) u i
    apply ((law u i).mul (db.const_mul 2).exp).congr_deriv
    ring
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (c.mono (Icc_subset_Icc_right ht.2)) d (intervalIntegrable_const (c:=(0:ℝ)))
  rw [intervalIntegral.integral_zero] at e
  have f : M 0 t * Real.exp (2*B t) = 0 := by
    simpa only [G,ini,zero_mul] using sub_eq_zero.mp e.symm
  exact (mul_eq_zero.mp f).resolve_right (Real.exp_pos _).ne'

/-- Every smooth real angle in a common open tube of solvability
gives a classical deformation on the full reference interval. -/
theorem family (hh : 0<h) (f : ℝ → ℝ) (pf : Function.Periodic f period)
    (sf : ContDiff ℝ ∞ f) {m : ℝ → ℝ} (cm : ContDiff ℝ ∞ m)
    (near : m =ᶠ[𝓝 0] id)
    (go : ∀ a, Reachable hh (start (realData f pf sf) (m a))) :
    let z := fun a => solve hh (start (realData f pf sf) (m a))
    let A := fun a => nativePhase hh (z a).1
    let M := fun a => amount hh (z a)
    Deformation h (A 0) A M ∧ A 0 0 = f ∧ ∀ a, M a 0 = m a := by
  let d := realData f pf sf
  have mom : ∀ j, Summable (fun n => Weighted.weight j n * ‖d n‖) :=
    Weighted.smooth_data_moments (fun x => (f x:ℂ))
      (fun x => congrArg Complex.ofReal (pf x)) (Complex.ofRealCLM.contDiff.comp sf)
  let z := fun a => solve hh (start d (m a))
  let A := fun a => nativePhase hh (z a).1
  let M := fun a => amount hh (z a)
  have real (a : ℝ) : Solves hh (start (realData f pf sf) (m a)) (z a) := (go a).solved
  obtain ⟨r,k⟩ := regularity (z:=z) hh (smooth_shift hh d mom cm go)
  have smooth : ∀ a t, ContDiff ℝ ∞ (A a t) := angle_smooth hh r
  have ini : M 0 0 = 0 := (real 0).initial.2.trans near.self_of_nhds
  refine ⟨⟨r,k,?_,fun a => (real a).initial.1.trans (real 0).initial.1.symm,
    ?_,smooth,fun a => angle_periodic hh (z a).1,
      fun a _ ht => (real a).derivatives (smooth a) ht⟩,
    (real 0).initial.1,fun a => (real a).initial.2⟩
  · exact fun _ ht => ⟨rfl,uncharged (A:=A) (M:=M) r k ini
      (fun _ hu => ((real 0).derivatives (smooth 0) hu).2) ht⟩
  · filter_upwards [near] with a ha
    exact (real a).initial.2.trans ha

end MigrationGeometry.RestartDuhamel.Charge.Basin
#print axioms MigrationGeometry.RestartDuhamel.Charge.Basin.uncharged
#print axioms MigrationGeometry.RestartDuhamel.Charge.Basin.family
