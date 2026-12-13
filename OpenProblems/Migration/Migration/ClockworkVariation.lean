import Migration.FluxFinal

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
open Flow Flow.SmoothPeriodicImmersion HeightWeight Evolution
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

/-- Weighted Cauchy-Schwarz, including zero weight and vanishing norms.
The discriminant argument needs no division by an integral. -/
private theorem weighted_length_pair {P A B : ℝ} {v f g : ℝ → ℝ}
    (hp : 0 < P) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (cv : Continuous v) (cf : Continuous f) (cg : Continuous g)
    (vp : ∀ x, 0 ≤ v x)
    (hf : (∫ x in (0:ℝ)..P, (f x)^2 * v x) ≤ A^2)
    (hg : (∫ x in (0:ℝ)..P, (g x)^2 * v x) ≤ B^2) :
    |∫ x in (0:ℝ)..P, f x * g x * v x| ≤ A*B := by
  let I := ∫ x in (0:ℝ)..P, f x * g x * v x
  have quad (t : ℝ) : 0 ≤ A^2*(t*t)+(-2*I)*t+B^2 := by
    have ca : Continuous (fun x => (t*t)*((f x)^2*v x)) :=
      continuous_const.mul ((cf.pow 2).mul cv)
    have cb : Continuous (fun x => (2*t)*(f x*g x*v x)) :=
      continuous_const.mul ((cf.mul cg).mul cv)
    have cc : Continuous (fun x => (g x)^2*v x) := (cg.pow 2).mul cv
    have cab : Continuous (fun x => (t*t)*((f x)^2*v x) - (2*t)*(f x*g x*v x)) :=
      ca.sub cb
    have h : 0 ≤ ∫ x in (0:ℝ)..P, (t*t)*((f x)^2*v x) - (2*t)*(f x*g x*v x) + (g x)^2*v x := by
      apply intervalIntegral.integral_nonneg hp.le
      intro x _
      nlinarith only [mul_nonneg (sq_nonneg (t*f x-g x)) (vp x)]
    rw [intervalIntegral.integral_add (cab.intervalIntegrable ..)
      (cc.intervalIntegrable ..),intervalIntegral.integral_sub
      (ca.intervalIntegrable ..) (cb.intervalIntegrable ..),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at h
    unfold I
    linarith only [h, mul_le_mul_of_nonneg_left hf (mul_self_nonneg t),hg]
  have d := discrim_le_zero quad
  unfold discrim at d
  exact abs_le_of_sq_le_sq (by linarith only [d]) (mul_nonneg ha hb)

private theorem length_flux (Y : ℝ → ℂ) (W : ℝ → ℝ)
    (sm : ContDiff ℝ ∞ Y) (reg : ∀ x, deriv Y x ≠ 0) (cw : Continuous W)
    {L : ℝ} (hn : 0 ≤ L)
    (bend : (∫ x in (0:ℝ)..PhysicalModes.period, curvature Y x ^ 2 * speed Y x) ≤ 400^2)
    (cost : (∫ x in (0:ℝ)..PhysicalModes.period, W x ^ 2 * speed Y x) ≤ L^2) :
    |HeightWeight.flux 0 Y W| ≤ 400 * L := by
  simp only [HeightWeight.flux,zero_mul,Real.exp_zero,mul_one,zero_sub,neg_mul,
    intervalIntegral.integral_neg,abs_neg]
  exact weighted_length_pair PhysicalModes.period_pos (by norm_num) hn
    (speed_smooth sm reg).continuous (curvature_smooth sm reg).continuous cw
    (fun x => (speed_pos reg x).le) bend cost

/-- A length variation bound at any launch whose elapsed time is positive.
The clock may be negative elsewhere. Extend only its germ at the launch. -/
theorem length_slope (P : Panel) (bend : P.Bending) {a : ℝ} (ha : a ∈ Ioo 0 P.S)
    (T : ℝ) (ht : T < P.t a) {L : ℝ} (hn : 0 ≤ L)
    (mass : Evolution.mass P.run.B (deriv P.t a) a (P.t a - T) ≤ L^2) :
    ∃ d : ℝ, HasDerivAt (fun v => HeightWeight.moment 0 (P.orbit v (P.t v - T))) d a ∧
      |d| ≤ 400 * L := by
  have near : {v | T < P.t v} ∈ 𝓝 a :=
    P.st.continuous.continuousAt (isOpen_Ioi.mem_nhds ht)
  obtain ⟨φ,sm,range,loc⟩ := local_cutoff near
  let u := fun v => P.t (φ v) - T
  have smooth : ContDiff ℝ ∞ u := (P.st.comp sm).sub contDiff_const
  have hu : u =ᶠ[𝓝 a] fun v => P.t v - T :=
    loc.mono fun _ eq => congrArg (fun v => P.t v - T) eq
  have du : deriv u a = deriv P.t a := hu.deriv_eq.trans
    (((P.st.differentiable (by simp) a).hasDerivAt.sub_const T).deriv)
  obtain ⟨D,eq,per,normal⟩ := P.run.flows.observation smooth.contDiffOn
    (fun v _ => sub_pos.mpr (range v))
  have at_a : D.position a = (P.run.B a).position (P.t a - T) := by
    rw [eq,observed,hu.eq_of_nhds]
  have base : jetEn 1 (liftedPhase (centreDir (P.f ∘ P.run.χ))
      (P.f ∘ P.run.χ) P.run.L a) ≤ 400^2 * P.run.r a := by
    apply P.run.data.bend
    change jetEn 1 (P.f (P.run.χ a)) ≤
      400^2 * (P.ρ (P.run.χ a) * (1-‖centreDir P.f (P.run.χ a)‖)^3)
    rw [P.same (Ioo_subset_Icc_self ha)]
    exact bend a ⟨ha.1,ha.2.le⟩
  have energy := (P.run.flows.bend_and_speed a (P.run.data.periodic_curve a)
    (P.run.data.pos a) (P.run.data.periodic_phase a)
    (P.run.data.phase.comp ((contDiff_const (c:=a)).prodMk contDiff_id))
    (P.run.data.velocity a) (by norm_num : (0:ℝ) < 400) base (sub_pos.mpr ht)).1
  refine ⟨_,(HeightWeight.moment_rate D per 0 ha.1).congr_of_eventuallyEq ?_,?_⟩
  · filter_upwards [hu] with v hv
    rw [eq,observed,hv]
    rfl
  · apply length_flux _ _ (D.position_slice_smooth ha.1) (D.immersion a ha.1)
      (D.frameNormal_smooth ha.1).continuous hn
    · rw [at_a]
      exact energy
    · rw [at_a,normal a ha.1,du,hu.eq_of_nhds]
      exact mass

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.length_slope
