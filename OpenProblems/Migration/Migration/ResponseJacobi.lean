import Migration.VariationSlope

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Evolution
open PhysicalModes Flow
open Flow.SmoothPeriodicImmersion
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

variable {γ : ℝ → ℝ → ℂ} {r : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
  {B : Members} {A : ℝ → ℝ → ℝ → ℝ}

/-- The launch derivative, corrected for a change of observation time
with derivative c at the chosen member s. -/
def response (B : Members) (c s u x : ℝ) :=
  launchNormal B s u x - c * force ((B s).position u) x

/-- A quadratic time shift realizes any prescribed clock derivative at s.
Its lower bound keeps all the shifted histories inside positive time. -/
private theorem time_shift (s c : ℝ) {d : ℝ} (hd : 0 < d) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ g s = 0 ∧ HasDerivAt g c s ∧ ∀ a, -d ≤ g a := by
  let y := fun a => c*(a-s)
  have hy : ContDiff ℝ ∞ y := contDiff_const.mul (contDiff_id.sub contDiff_const)
  have dy : HasDerivAt y c s := by
    simpa using ((hasDerivAt_id' s).sub_const s).const_mul c
  refine ⟨fun a => y a + (y a)^2/d,hy.add ((hy.pow 2).div_const d),by simp [y],?_,?_⟩
  · apply (dy.add ((dy.pow 2).div_const d)).congr_deriv
    simp [y]
  · intro a
    rw [←sub_le_iff_le_add',le_div_iff₀ hd]
    nlinarith only [sq_nonneg (y a + d/2),sq_nonneg d]

theorem response_family (p : Evolution γ r f B A) (s c : ℝ) {d : ℝ} (hd : 0 < d) :
    ∃ C : ℝ → SmoothPeriodicImmersion (Ioi d), SmoothLaunchFamily univ C ∧
      (∀ a, (C a).HasElasticNormalVelocity) ∧
      (∀ a, (C a).period = PhysicalModes.period) ∧
      (∀ a v, d < v → Function.Periodic ((C a).position v) PhysicalModes.period) ∧
      ∀ v, d < v → (C s).position v = (B s).position v ∧
        (C s).frameTangential v = A s v ∧ launchNormal C s v = response B c s v := by
  obtain ⟨g,sg,gz,dg,low⟩ := time_shift s c hd
  have pos (a v : ℝ) (hv : d < v) : 0 < v+g a := by linarith only [hv,low a]
  let C : ℝ → SmoothPeriodicImmersion (Ioi d) := fun a =>
    { time_open := isOpen_Ioi
      period := PhysicalModes.period
      period_pos := PhysicalModes.period_pos
      position := fun v => (B a).position (v+g a)
      joint_smooth := (B a).joint_smooth.comp
        (f:=fun z : ℝ × ℝ => (z.1+g a,z.2))
        ((contDiff_fst.add contDiff_const).prodMk contDiff_snd).contDiffOn
        (fun z hz => ⟨pos a z.1 hz.1,mem_univ _⟩)
      periodic := fun v hv => p.periodic a _ (pos a v hv)
      immersion := fun v hv => (B a).immersion _ (pos a v hv) }
  have cv (a v : ℝ) (hv : d < v) (x : ℝ) :
      (C a).velocity v x = (B a).velocity (v+g a) x := by
    have h := ((B a).position_time_hasDerivAt (pos a v hv) x).scomp v
      ((hasDerivAt_id' v).add_const (g a))
    change deriv (fun y => (B a).position (y+g a) x) v = _
    simpa only [Function.comp_def,one_smul] using h.deriv
  refine ⟨C,?_,?_,fun _ => rfl,fun a v hv => (C a).periodic v hv,?_⟩
  · unfold SmoothLaunchFamily
    have sm : ContDiffOn ℝ ∞ (fun z : ℝ × (ℝ × ℝ) =>
        (B z.1).position z.2.1 z.2.2) (univ ×ˢ (Ioi 0 ×ˢ univ)) := p.smooth
    exact sm.comp (f:=fun z : ℝ × (ℝ × ℝ) => (z.1,z.2.1+g z.1,z.2.2))
      (contDiff_fst.prodMk (((contDiff_fst.comp contDiff_snd).add (sg.comp contDiff_fst)).prodMk
        (contDiff_snd.comp contDiff_snd))).contDiffOn
      (fun z hz => ⟨mem_univ _,pos z.1 z.2.1 hz.2.1,mem_univ _⟩)
  · intro a v hv x
    rw [frameNormal,cv a v hv x]
    exact p.elastic a _ (pos a v hv) x
  · intro v hv
    have hv' := hd.trans hv
    have same : (C s).position v = (B s).position v := by
      change (B s).position (v+g s) = _
      rw [gz,add_zero]
    refine ⟨same,?_,?_⟩
    · rw [←p.tangent s v hv']
      funext x
      rw [frameTangential,cv s v hv x,same,gz,add_zero]
      rfl
    · funext x
      have obs : v+g s ∈ Ioi (0:ℝ) := pos s v hv
      have diag := launch_diagonal_hasDerivAt B isOpen_univ p.smooth (mem_univ s)
        (dg.const_add v) (hasDerivAt_const s x) obs
      have eq : launchField C s v x = launchField B s v x + c • (B s).velocity v x := by
        change deriv (fun a => (B a).position (v+g a) x) s = _
        simpa only [zero_smul,add_zero,gz] using diag.deriv
      unfold response launchNormal
      rw [same,eq,inner_add_left,real_inner_smul_left,←frameNormal,p.elastic s _ hv',
        mul_neg,sub_eq_add_neg]

/-- The clock-corrected normal field satisfies the gauged physical Jacobi
equation on the original member with its original tangential drift. -/
theorem response_jacobi (p : Evolution γ r f B A) (s c : ℝ) {u : ℝ} (hu : 0 < u) (x : ℝ) :
    let Y := (B s).position u
    let W := response B c s u
    HasDerivAt (fun v => response B c s v x)
      (-normalForceVariation Y W x + A s u x * arcDerivative Y W x) u := by
  obtain ⟨C,sm,flow,_,per,eq⟩ := p.response_family s c (half_pos hu)
  have h : u ∈ Ioi (u/2) := half_lt_self hu
  have der := launchNormal_gauged_hasDerivAt C isOpen_univ sm (fun a _ => flow a)
    (mem_univ s) h PhysicalModes.period_pos (fun a _ => per a u h) x
  dsimp only at der
  rw [(eq u h).1,(eq u h).2.1,(eq u h).2.2] at der
  apply der.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioi.mem_nhds h] with v hv
  exact congrFun (eq v hv).2.2.symm x

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Evolution
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Evolution.response_jacobi
