import Migration.Carrier.Ordinary.FullAngle

/-! # Dissipation of the full bending energy in every winding class -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Ordinary

section
open RestartDuhamel RestartDuhamel.PhysicalModes RestartDuhamel.AngleRecovery
  RestartDuhamel.GeometricRate
variable {h m t r s R D k E B T : ℝ} {j : ℕ} {x z : ℝ}
  {f g : ℝ → ℝ} {θ ψ : ℝ → ℝ → ℝ}


/-- Differentiation under the integral sign in one argument, and symmetry
in the other, avoid mixed derivatives at the time endpoints. -/
theorem Pathway.en_rate (p : Pathway h m θ) {k j : ℕ} {s : ℝ}
    (parts : ∀ u v, (∫ x in (0:ℝ)..period, iteratedDeriv k (θ u) x * iteratedDeriv k (θ v) x)
      = s*(∫ x in (0:ℝ)..period, θ u x * iteratedDeriv j (θ v) x))
    {t : ℝ} (ht : t∈Ioo 0 h) :
    HasDerivAt (fun r => jetEn k (θ r))
      (2*(s*(∫ x in (0:ℝ)..period, AngleRecovery.phaseRate (angle m (θ t)) x * iteratedDeriv j (θ t) x))) t := by
  let F := fun u v => s * (∫ x in (0:ℝ)..period, θ u x * iteratedDeriv j (θ v) x)
  let D := fun u v => s * (∫ x in (0:ℝ)..period, AngleRecovery.phaseRate (angle m (θ u)) x * iteratedDeriv j (θ v) x)
  have sym (u v) : F u v=F v u := by
    unfold F
    rw [←parts,←parts]
    exact intervalIntegral.integral_congr (fun _ _ => mul_comm _ _)
  have cd : Continuous (Function.uncurry D) := by
    change Continuous (fun u : ℝ×ℝ => s * (∫ x in (0:ℝ)..period, AngleRecovery.phaseRate (angle m (θ u.1)) x * iteratedDeriv j (θ u.2) x))
    have c : Continuous (fun z : (ℝ×ℝ)×ℝ =>
        AngleRecovery.phaseRate (angle m (θ z.1.1)) z.2 * iteratedDeriv j (θ z.1.2) z.2) :=
      (p.rhs_cont.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).mul
        ((p.joint j).comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
    have hc := (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ:=volume)
        (f:=fun (u : ℝ×ℝ) x => AngleRecovery.phaseRate (angle m (θ u.1)) x * iteratedDeriv j (θ u.2) x) c 0 period)
    exact hc.const_mul s
  have du (u : ℝ) (hu : u ∈ Ioo 0 h) (v : ℝ) :
      HasDerivAt (fun w => F w v) (D u v) u := by
    have c : Continuous (fun z : ℝ×ℝ => iteratedDeriv j (θ v) z.2) :=
      (smooth_jet (p.smooth v) j).comp continuous_snd
    exact (Flow.hasDerivAt_intervalIntegral_of_continuousOn (a:=0) (b:=period)
      (F:=fun r x => θ r x * iteratedDeriv j (θ v) x)
      (D:=fun r x => AngleRecovery.phaseRate (angle m (θ r)) x * iteratedDeriv j (θ v) x)
      isOpen_Ioo (p.cont.mul c).continuousOn (p.rhs_cont.mul c).continuousOn
      (fun r hr x _ => (p.rate r hr x).mul_const _) hu).const_mul _
  have eq : (fun r => jetEn k (θ r)) = fun r => F r r := by
    funext r
    unfold jetEn F
    rw [←parts]
    exact intervalIntegral.integral_congr (fun _ _ => pow_two _)
  rw [eq]
  exact symmetric_rate (F:=F) (D:=D) isOpen_Ioo sym cd du ht

theorem Pathway.first_rate (p : Pathway h m θ) {t : ℝ} (ht : t ∈ Ioo 0 h) :
    HasDerivAt (fun r => jetEn 1 (θ r)) (-2 * (∫ x in (0:ℝ)..period,
      iteratedDeriv 2 (θ t) x * AngleRecovery.phaseRate (angle m (θ t)) x)) t := by
  have eq (u v : ℝ) : (∫ x in (0:ℝ)..period,
      iteratedDeriv 1 (θ u) x * iteratedDeriv 1 (θ v) x) =
      -1*(∫ x in (0:ℝ)..period, θ u x * iteratedDeriv 2 (θ v) x) := by
    have a := jet_parts (p.smooth u) (p.periodic u) (p.smooth v) (p.periodic v) 0 1
    simp only [iteratedDeriv_zero, Nat.reduceAdd] at a
    rw [a]
    ring
  apply (p.en_rate eq ht).congr_deriv
  rw [show (∫ x in (0:ℝ)..period, AngleRecovery.phaseRate (angle m (θ t)) x * iteratedDeriv 2 (θ t) x) =
    ∫ x in (0:ℝ)..period, iteratedDeriv 2 (θ t) x * AngleRecovery.phaseRate (angle m (θ t)) x from
    intervalIntegral.integral_congr (fun _ _ => mul_comm _ _)]
  ring

theorem Pathway.second_rate (p : Pathway h m θ) {t : ℝ} (ht : t ∈ Ioo 0 h) :
    HasDerivAt (fun r => jetEn 2 (θ r)) (2 * (∫ x in (0:ℝ)..period,
      AngleRecovery.phaseRate (angle m (θ t)) x * iteratedDeriv 4 (θ t) x)) t := by
  have eq (u v : ℝ) : (∫ x in (0:ℝ)..period,
      iteratedDeriv 2 (θ u) x * iteratedDeriv 2 (θ v) x) =
      1*(∫ x in (0:ℝ)..period, θ u x * iteratedDeriv 4 (θ v) x) := by
    have a := jet_parts (p.smooth u) (p.periodic u) (p.smooth v) (p.periodic v) 0 3
    have b := jet_parts (p.smooth u) (p.periodic u) (p.smooth v) (p.periodic v) 1 2
    simp only [iteratedDeriv_zero, Nat.reduceAdd] at a b
    rw [a,b,neg_neg,one_mul]
  simpa only [one_mul] using p.en_rate eq ht

theorem Pathway.wound_rate (p : Pathway h m θ) (ht : t ∈ Ioo 0 h) :
    HasDerivAt (fun s => jetEn 1 (raised m θ s)) (-2 * (∫ x in (0:ℝ)..period,
      iteratedDeriv 2 (raised m θ t) x * AngleRecovery.phaseRate (raised m θ t) x)) t := by
  have e : (fun s => jetEn 1 (raised m θ s)) = fun s => jetEn 1 (θ s) + period * m^2 :=
    funext fun s => angle_energy m (p.smooth s) (p.periodic s)
  rw [e,raised,angle_dd m ((p.smooth t).differentiable (by simp))]
  exact (p.first_rate ht).add_const _

theorem Pathway.full_cont (p : Pathway h m θ) :
    Continuous (fun s => jetEn 1 (raised m θ s)) := by
  have e : (fun s => jetEn 1 (raised m θ s)) = fun s => jetEn 1 (θ s) + period * m^2 :=
    funext fun s => angle_energy m (p.smooth s) (p.periodic s)
  rw [e]
  exact (p.en_cont 1).add continuous_const

end

/-! ## Dissipation with periodic derivatives -/

section
open RestartDuhamel RestartDuhamel.PhysicalModes RestartDuhamel.AngleRecovery
  RestartDuhamel.GeometricRate
variable {h m t r s R D k E B T : ℝ} {j : ℕ} {x z : ℝ}
  {f g : ℝ → ℝ} {θ ψ : ℝ → ℝ → ℝ}


private def bendingFlux (f : ℝ → ℝ) (x : ℝ) :=
  -2 * iteratedDeriv 2 f x * AngleRecovery.normalRate f x - (iteratedDeriv 1 f x)^2 * AngleRecovery.tangentRate f x

private theorem bendingFlux_deriv {f : ℝ → ℝ} (sm : ContDiff ℝ ∞ f) (x : ℝ) :
    HasDerivAt (bendingFlux f) (-2 * (iteratedDeriv 2 f x * AngleRecovery.phaseRate f x) +
      AngleRecovery.average (AngleRecovery.stress f) * (iteratedDeriv 1 f x)^2 + 2 * (AngleRecovery.normalRate f x)^2) x := by
  obtain ⟨dT, dN⟩ := frame_rate_derivatives (sm.of_le (by decide)) x
  apply ((((diff_jet sm 2 x).const_mul (-2 : ℝ)).mul dN).sub
    (((diff_jet sm 1 x).pow 2).mul dT)).congr_deriv
  simp only [AngleRecovery.normalRate, Nat.reduceAdd, Pi.pow_apply]
  ring

private theorem bendingFlux_edge {f : ℝ → ℝ} (sm : ContDiff ℝ ∞ f)
    (per : ∀ j : ℕ, Function.Periodic (iteratedDeriv (j+1) f) period) : bendingFlux f period = bendingFlux f 0 := by
  have c : Continuous (AngleRecovery.stress f) := continuous_stress (sm.of_le (by decide))
  have h : integralStress f period = integralStress f 0 := by
    unfold integralStress
    rw [intervalIntegral.integral_same,
      intervalIntegral.integral_sub (c.intervalIntegrable ..) intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, AngleRecovery.average]
    field_simp [PhysicalModes.period_pos.ne']
    ring
  have edge (j : ℕ) : iteratedDeriv (j+1) f period = iteratedDeriv (j+1) f 0 := by
    simpa using per j 0
  have a : iteratedDeriv 1 f period = iteratedDeriv 1 f 0 := edge 0
  have b : iteratedDeriv 2 f period = iteratedDeriv 2 f 0 := edge 1
  have c₃ : iteratedDeriv 3 f period = iteratedDeriv 3 f 0 := edge 2
  simp only [bendingFlux, AngleRecovery.normalRate, AngleRecovery.tangentRate, h, a, b, c₃]

/-- The spatial energy law for an angle with periodic derivatives in the normalized gauge. -/
theorem phase_bending_identity {f : ℝ → ℝ} (sm : ContDiff ℝ ∞ f)
    (per : ∀ j : ℕ, Function.Periodic (iteratedDeriv (j+1) f) period) :
    -2 * (∫ x in (0:ℝ)..period, iteratedDeriv 2 f x * AngleRecovery.phaseRate f x) +
      AngleRecovery.average (AngleRecovery.stress f) * jetEn 1 f = -2 * (∫ x in (0:ℝ)..period, (AngleRecovery.normalRate f x)^2) := by
  have cp : Continuous (AngleRecovery.phaseRate f) := by
    simp_rw [show AngleRecovery.phaseRate f = fun x => -iteratedDeriv 4 f x + phaseNonlin f x from
      funext (phaseRate_split f)]
    exact (smooth_jet sm 4).neg.add (phaseNonlin_cont sm)
  have c₁ : Continuous (fun x => -2 * (iteratedDeriv 2 f x * AngleRecovery.phaseRate f x)) :=
    ((smooth_jet sm 2).mul cp).const_mul (-2 : ℝ)
  have c₂ : Continuous (fun x => AngleRecovery.average (AngleRecovery.stress f) * (iteratedDeriv 1 f x)^2) :=
    ((smooth_jet sm 1).pow 2).const_mul (AngleRecovery.average (AngleRecovery.stress f))
  have cn : Continuous (AngleRecovery.normalRate f) :=
    ((smooth_jet sm 3).add (((smooth_jet sm 1).pow 3).div_const 2)).neg
  have c₃ : Continuous (fun x => 2 * (AngleRecovery.normalRate f x)^2) := (cn.pow 2).const_mul (2 : ℝ)
  have c₁₂ : Continuous (fun x => -2 * (iteratedDeriv 2 f x * AngleRecovery.phaseRate f x) +
      AngleRecovery.average (AngleRecovery.stress f) * (iteratedDeriv 1 f x)^2) := c₁.add c₂
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := period)
    (fun x _ => bendingFlux_deriv sm x) (((c₁.add c₂).add c₃).intervalIntegrable ..)
  rw [bendingFlux_edge sm per, sub_self,
    intervalIntegral.integral_add (c₁₂.intervalIntegrable ..) (c₃.intervalIntegrable ..),
    intervalIntegral.integral_add (c₁.intervalIntegrable ..) (c₂.intervalIntegrable ..),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at eq
  unfold jetEn
  linarith only [eq]

theorem Pathway.bending_rate (p : Pathway h m θ) {r : ℝ} (hr : 0<r)
    {t : ℝ} (ht : t ∈ Ioo 0 h) :
    HasDerivAt (fun u => jetEn 1 (raised m θ u) / radiusFromPhase r (raised m θ) u)
      ((-2 * (∫ x in (0:ℝ)..period, (AngleRecovery.normalRate (raised m θ t) x)^2)) / radiusFromPhase r (raised m θ) t) t := by
  have rp := metric_positive hr (raised m θ) t
  apply ((p.wound_rate ht).div (p.r_rate r t) rp.ne').congr_deriv
  rw [←phase_bending_identity (p.angular t) (jet_cycle m (p.smooth t) (p.periodic t))]
  field_simp
  ring

theorem Pathway.bending_bound (p : Pathway h m θ) (hr : 0<r)
    (base : jetEn 1 (raised m θ 0) ≤ E*r) {t : ℝ} (ht : t ∈ Icc 0 h) :
    jetEn 1 (raised m θ t) ≤ E * radiusFromPhase r (raised m θ) t := by
  have c : Continuous (fun u => jetEn 1 (raised m θ u) / radiusFromPhase r (raised m θ) u) :=
    p.full_cont.div (p.r_cont r) (fun u => (metric_positive hr (raised m θ) u).ne')
  apply (div_le_iff₀ (metric_positive hr (raised m θ) t)).mp
  refine (nonincrease ht.1 c.continuousOn ?_).trans ?_
  · intro x hx
    refine ⟨_,?_,p.bending_rate hr (t:=x) ⟨hx.1,hx.2.trans_le ht.2⟩⟩
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num)
      (intervalIntegral.integral_nonneg PhysicalModes.period_pos.le (fun _ _ => sq_nonneg _)))
      (metric_positive hr (raised m θ) x).le
  · rw [metric_launch]
    exact (div_le_iff₀ hr).mpr base

end

end Ordinary

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Ordinary.Pathway.wound_rate
#print axioms MigrationGeometry.Carrier.Ordinary.Pathway.second_rate
#print axioms MigrationGeometry.Carrier.Ordinary.Pathway.bending_rate
#print axioms MigrationGeometry.Carrier.Ordinary.Pathway.bending_bound
