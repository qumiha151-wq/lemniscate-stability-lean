import Migration.ContinuationPairing

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery
open PhysicalModes
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

/-- A generic diagonal derivative with no time regularity assumed of the test family. -/
private theorem difference_pair {u d g : ℝ → ℝ → ℝ} {I : Set ℝ} (o : IsOpen I)
    (cu : Continuous (Function.uncurry u)) (cd : Continuous (Function.uncurry d))
    (cg : Continuous (Function.uncurry g))
    (du : ∀ t ∈ I, ∀ x, HasDerivAt (fun s => u s x) (d t x) t)
    (sym : ∀ s t, (∫ x in (0:ℝ)..period, u s x * g t x) =
                  ∫ x in (0:ℝ)..period, u t x * g s x)
    {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s => ∫ x in (0:ℝ)..period, u s x * g s x)
      (2 * (∫ x in (0:ℝ)..period, d t x * g t x)) t := by
  let F := fun s r => ∫ x in (0:ℝ)..period, u s x * g r x
  let D := fun s r => ∫ x in (0:ℝ)..period, d s x * g r x
  have c : Continuous (Function.uncurry D) := by
    have h : Continuous (fun z : (ℝ×ℝ)×ℝ => d z.1.1 z.2 * g z.1.2 z.2) :=
      (cd.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).mul
        (cg.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ:=volume)
        (f:=fun (z : ℝ×ℝ) x => d z.1 x * g z.2 x) h 0 period
  have e (s : ℝ) (hs : s ∈ I) (r : ℝ) : HasDerivAt (fun w => F w r) (D s r) s := by
    have gc : Continuous (fun z : ℝ×ℝ => g r z.2) := cg.comp (continuous_const.prodMk continuous_snd)
    exact Flow.hasDerivAt_intervalIntegral_of_continuousOn (a:=0) (b:=period)
      (F:=fun w x => u w x * g r x) (D:=fun w x => d w x * g r x)
      o (cu.mul gc).continuousOn (cd.mul gc).continuousOn
      (fun w hw x _ => (du w hw x).mul_const _) hs
  exact symmetric_rate (F:=F) (D:=D) o sym c e ht

private theorem fourth_parts {f g : ℝ → ℝ} (sf : ContDiff ℝ ∞ f)
    (pf : Function.Periodic f period) (sg : ContDiff ℝ ∞ g) (pg : Function.Periodic g period) :
    (∫ x in (0:ℝ)..period, f x * iteratedDeriv 4 g x) =
    ∫ x in (0:ℝ)..period, iteratedDeriv 2 f x * iteratedDeriv 2 g x := by
  have a := jet_parts sf pf sg pg 0 3
  have b := jet_parts sf pf sg pg 1 2
  simp only [iteratedDeriv_zero, Nat.reduceAdd] at a b
  rw [a,b,neg_neg]

private theorem fourth_pair {f g : ℝ → ℝ} (sf : ContDiff ℝ ∞ f)
    (pf : Function.Periodic f period) (sg : ContDiff ℝ ∞ g) (pg : Function.Periodic g period) :
    (∫ x in (0:ℝ)..period, f x * (g x + iteratedDeriv 4 g x)) =
      (∫ x in (0:ℝ)..period, f x * g x) +
        ∫ x in (0:ℝ)..period, iteratedDeriv 2 f x * iteratedDeriv 2 g x := by
  have a : Continuous (fun x => f x * g x) := sf.continuous.mul sg.continuous
  have b : Continuous (fun x => f x * iteratedDeriv 4 g x) := sf.continuous.mul (smooth_jet sg 4)
  simp_rw [mul_add]
  rw [intervalIntegral.integral_add (a.intervalIntegrable ..) (b.intervalIntegrable ..),
    fourth_parts sf pf sg pg]

private theorem difference_bound {f n : ℝ → ℝ} (sf : ContDiff ℝ ∞ f)
    (pf : Function.Periodic f period) (cn : Continuous n) :
    2 * (∫ x in (0:ℝ)..period, (-iteratedDeriv 4 f x+n x)*(f x+iteratedDeriv 4 f x)) ≤
      jetEn 0 f + 2 * (∫ x in (0:ℝ)..period, (n x)^2) := by
  let j := iteratedDeriv 4 f
  have cj : Continuous j := smooth_jet sf 4
  have cf := sf.continuous
  have a : Continuous (fun x => 2*((-j x+n x)*(f x+j x))) :=
    ((cj.neg.add cn).mul (cf.add cj)).const_mul _
  have b : Continuous (fun x => 2*(f x*j x)) := (cf.mul cj).const_mul _
  have c : Continuous (fun x => (f x)^2) := cf.pow _
  have d : Continuous (fun x => 2*(n x)^2) := (cn.pow 2).const_mul _
  have point (x : ℝ) (_ : x ∈ Icc 0 period) :
      2*((-j x+n x)*(f x+j x)) + 2*(f x*j x) ≤ (f x)^2 + 2*(n x)^2 := by
    nlinarith only [sq_nonneg (f x-n x), sq_nonneg (j x-n x), sq_nonneg (j x)]
  have m := intervalIntegral.integral_mono_on (μ:=volume) period_pos.le
    ((a.add b).intervalIntegrable ..) ((c.add d).intervalIntegrable ..) point
  simp only [Pi.add_apply] at m
  rw [intervalIntegral.integral_add (a.intervalIntegrable ..) (b.intervalIntegrable ..),
    intervalIntegral.integral_add (c.intervalIntegrable ..) (d.intervalIntegrable ..),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at m
  have nn : 0 ≤ ∫ x in (0:ℝ)..period, f x * j x := by
    unfold j
    rw [fourth_parts sf pf sf pf]
    exact intervalIntegral.integral_nonneg period_pos.le (fun _ _ => mul_self_nonneg _)
  rw [jetEn,iteratedDeriv_zero]
  apply le_trans _ m
  exact le_add_of_nonneg_right (mul_nonneg (by norm_num) nn)

private theorem jet_sub {f g : ℝ → ℝ} (sf : ContDiff ℝ ∞ f)
    (sg : ContDiff ℝ ∞ g) (x : ℝ) :
    iteratedDeriv 4 (f - g) x = iteratedDeriv 4 f x - iteratedDeriv 4 g x :=
  iteratedDeriv_sub (sf.of_le (by decide)).contDiffAt (sg.of_le (by decide)).contDiffAt

/-- Differential control of the squared zero and second jet distance between two
paths on the common time interval, using the actual nonlinear difference. -/
theorem PhasePath.difference_rate {h k : ℝ} {θ ψ : ℝ → ℝ → ℝ}
    (p : PhasePath h θ) (q : PhasePath k ψ) {t : ℝ} (ht : t ∈ Ioo 0 h) (ht' : t ∈ Ioo 0 k) :
    ∃ d : ℝ, HasDerivAt (fun s => jetEn 0 (θ s-ψ s) + jetEn 2 (θ s-ψ s)) d t ∧
      d ≤ jetEn 0 (θ t-ψ t) + 2 * (∫ x in (0:ℝ)..period,
        (phaseNonlin (θ t) x - phaseNonlin (ψ t) x)^2) := by
  let u := fun s => θ s - ψ s
  let G := fun s x => u s x + iteratedDeriv 4 (u s) x
  let N := fun s x => phaseNonlin (θ s) x - phaseNonlin (ψ s) x
  let D := fun s x => -iteratedDeriv 4 (u s) x + N s x
  have su (s : ℝ) : ContDiff ℝ ∞ (u s) := (p.smooth s).sub (q.smooth s)
  have pu (s : ℝ) : Function.Periodic (u s) period := by
    intro x
    simp only [u, Pi.sub_apply, p.periodic s x, q.periodic s x]
  have cu : Continuous (Function.uncurry u) := p.cont.sub q.cont
  have cj : Continuous (fun z : ℝ×ℝ => iteratedDeriv 4 (u z.1) z.2) := by
    simp only [u, jet_sub (p.smooth _) (q.smooth _)]
    exact (p.joint 4).sub (q.joint 4)
  have cg : Continuous (Function.uncurry G) := cu.add cj
  have cn : Continuous (Function.uncurry N) := p.nonlin_cont.sub q.nonlin_cont
  have cd : Continuous (Function.uncurry D) := cj.neg.add cn
  have du (s : ℝ) (hs : s ∈ Ioo 0 h ∩ Ioo 0 k) (x : ℝ) :
      HasDerivAt (fun r => u r x) (D s x) s := by
    apply ((p.rate s hs.1 x).sub (q.rate s hs.2 x)).congr_deriv
    unfold D N u
    rw [phaseRate_split, phaseRate_split, jet_sub (p.smooth s) (q.smooth s)]
    ring
  have sym (s r : ℝ) : (∫ x in (0:ℝ)..period, u s x * G r x) =
      ∫ x in (0:ℝ)..period, u r x * G s x := by
    unfold G
    rw [fourth_pair (su s) (pu s) (su r) (pu r), fourth_pair (su r) (pu r) (su s) (pu s)]
    exact congrArg₂ (· + ·) (intervalIntegral.integral_congr (fun _ _ => mul_comm _ _))
      (intervalIntegral.integral_congr (fun _ _ => mul_comm _ _))
  have diag : (fun s => jetEn 0 (θ s-ψ s) + jetEn 2 (θ s-ψ s)) =
      fun s => ∫ x in (0:ℝ)..period, u s x * G s x := by
    funext s
    unfold G
    rw [fourth_pair (su s) (pu s) (su s) (pu s)]
    simp only [jetEn, u, iteratedDeriv_zero, pow_two]
  refine ⟨_, ?_, difference_bound (n:=N t) (su t) (pu t)
    ((phaseNonlin_cont (p.smooth t)).sub (phaseNonlin_cont (q.smooth t)))⟩
  rw [diag]
  exact difference_pair (u:=u) (d:=D) (g:=G) (isOpen_Ioo.inter isOpen_Ioo)
    cu cd cg du sym ⟨ht,ht'⟩

end MigrationGeometry.RestartDuhamel.AngleRecovery
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.PhasePath.difference_rate
