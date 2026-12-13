import Migration.ContinuationPath

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery
open PhysicalModes
set_option maxHeartbeats 370000
set_option backward.isDefEq.respectTransparency false


open Filter
open scoped Topology

/-- Differentiating the diagonal of a symmetric pairing requires just one
time derivative of the *first* argument. -/
theorem symmetric_rate {F D : ℝ → ℝ → ℝ} {I : Set ℝ} (o : IsOpen I)
    (sym : ∀ u v, F u v = F v u) (c : Continuous (Function.uncurry D))
    (d : ∀ u ∈ I, ∀ v, HasDerivAt (fun w => F w v) (D u v) u) {t : ℝ} (ht : t∈I) :
    HasDerivAt (fun w => F w w) (2*D t t) t := by
  let E := fun a : ℝ => (1 : ℝ →L[ℝ] ℝ).smulRight a
  have ec : Continuous E := (show ContDiff ℝ 1 E from contDiff_const.smulRight contDiff_id).continuous
  have n := (o.prod o).mem_nhds (x:=(t,t)) ⟨ht,ht⟩
  have da : ∀ᶠ u : ℝ×ℝ in 𝓝 (t,t), HasFDerivAt (fun r => F r u.2) (E (D u.1 u.2)) u.1 := by
    filter_upwards [n] with u hu
    exact (d _ hu.1 _).hasFDerivAt
  have db : ∀ᶠ u : ℝ×ℝ in 𝓝 (t,t), HasFDerivAt (fun r => F u.1 r) (E (D u.2 u.1)) u.2 := by
    filter_upwards [n] with u hu
    rw [show (fun r => F u.1 r)=(fun r => F r u.1) from funext (sym _)]
    exact (d _ hu.2 _).hasFDerivAt
  have p := hasStrictFDerivAt_uncurry_coprod (f:=F) (f₁:=fun u v => E (D u v))
    (f₂:=fun u v => E (D v u)) da db (ec.comp c).continuousAt
    (ec.comp (c.comp continuous_swap)).continuousAt
  have h := p.hasFDerivAt.comp_hasDerivAt (f:=fun u : ℝ => (u,u)) t ((hasDerivAt_id' t).prodMk (hasDerivAt_id' t))
  apply h.congr_deriv
  change 1*D t t + 1*D t t = 2*D t t
  ring

/-- Periodic integration by parts, with the second jet moving to the first. -/
theorem jet_parts {f g : ℝ → ℝ} (sf : ContDiff ℝ ∞ f) (pf : Function.Periodic f period)
    (sg : ContDiff ℝ ∞ g) (pg : Function.Periodic g period) (j k : ℕ) :
    (∫ x in (0:ℝ)..period, iteratedDeriv j f x * iteratedDeriv (k+1) g x) =
    -(∫ x in (0:ℝ)..period, iteratedDeriv (j+1) f x * iteratedDeriv k g x) := by
  have c : Continuous (fun x => iteratedDeriv (j+1) f x * iteratedDeriv k g x) :=
    (smooth_jet sf _).mul (smooth_jet sg _)
  have d : Continuous (fun x => iteratedDeriv j f x * iteratedDeriv (k+1) g x) :=
    (smooth_jet sf _).mul (smooth_jet sg _)
  have p := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=period)
    (fun x _ => (diff_jet sf j x).mul (diff_jet sg k x)) ((c.add d).intervalIntegrable ..)
  simp only [Pi.mul_apply,jet_edge pf,jet_edge pg,sub_self] at p
  rw [intervalIntegral.integral_add (c.intervalIntegrable ..) (d.intervalIntegrable ..)] at p
  linarith only [p]

variable {h : ℝ} {θ : ℝ → ℝ → ℝ}

/-- Differentiation under the integral sign in one argument, and symmetry
in the other, avoid mixed derivatives at the time endpoints. -/
theorem PhasePath.en_rate (p : PhasePath h θ) {k j : ℕ} {s : ℝ}
    (parts : ∀ u v, (∫ x in (0:ℝ)..period, iteratedDeriv k (θ u) x * iteratedDeriv k (θ v) x)
      = s*(∫ x in (0:ℝ)..period, θ u x * iteratedDeriv j (θ v) x))
    {t : ℝ} (ht : t∈Ioo 0 h) :
    HasDerivAt (fun r => jetEn k (θ r))
      (2*(s*(∫ x in (0:ℝ)..period, phaseRate (θ t) x * iteratedDeriv j (θ t) x))) t := by
  let F := fun u v => s * (∫ x in (0:ℝ)..period, θ u x * iteratedDeriv j (θ v) x)
  let D := fun u v => s * (∫ x in (0:ℝ)..period, phaseRate (θ u) x * iteratedDeriv j (θ v) x)
  have sym (u v) : F u v=F v u := by
    unfold F
    rw [←parts,←parts]
    exact intervalIntegral.integral_congr (fun _ _ => mul_comm _ _)
  have cd : Continuous (Function.uncurry D) := by
    change Continuous (fun u : ℝ×ℝ => s * (∫ x in (0:ℝ)..period, phaseRate (θ u.1) x * iteratedDeriv j (θ u.2) x))
    have c : Continuous (fun z : (ℝ×ℝ)×ℝ =>
        phaseRate (θ z.1.1) z.2 * iteratedDeriv j (θ z.1.2) z.2) :=
      (p.rhs_cont.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).mul
        ((p.joint j).comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
    have hc := (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ:=volume)
        (f:=fun (u : ℝ×ℝ) x => phaseRate (θ u.1) x * iteratedDeriv j (θ u.2) x) c 0 period)
    exact hc.const_mul s
  have du (u : ℝ) (hu : u ∈ Ioo 0 h) (v : ℝ) :
      HasDerivAt (fun w => F w v) (D u v) u := by
    have c : Continuous (fun z : ℝ×ℝ => iteratedDeriv j (θ v) z.2) :=
      (smooth_jet (p.smooth v) j).comp continuous_snd
    exact (Flow.hasDerivAt_intervalIntegral_of_continuousOn (a:=0) (b:=period)
      (F:=fun r x => θ r x * iteratedDeriv j (θ v) x)
      (D:=fun r x => phaseRate (θ r) x * iteratedDeriv j (θ v) x)
      isOpen_Ioo (p.cont.mul c).continuousOn (p.rhs_cont.mul c).continuousOn
      (fun r hr x _ => (p.rate r hr x).mul_const _) hu).const_mul _
  have eq : (fun r => jetEn k (θ r)) = fun r => F r r := by
    funext r
    unfold jetEn F
    rw [←parts]
    exact intervalIntegral.integral_congr (fun _ _ => pow_two _)
  rw [eq]
  exact symmetric_rate (F:=F) (D:=D) isOpen_Ioo sym cd du ht

end MigrationGeometry.RestartDuhamel.AngleRecovery
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.PhasePath.en_rate
