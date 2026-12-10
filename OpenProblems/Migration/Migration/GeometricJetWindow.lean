import Migration.GeometricClockRecovery

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.OneSided.Realization
open Flow NativeGauge PhysicalModes GeometricRate

variable {a b : ℝ} {D : ClosedMaterial a b} {ab : a < b} {φ : ℝ → ℝ} (R : Realization D ab φ)

private def timeAt (t : ℝ) := unfoldTime a b (R.clock t)
private def firstAt (t x : ℝ) := turn R.F (timeAt R t) x
private def secondAt (t x : ℝ) := bend R.F (timeAt R t) x

private theorem jet_eq {t : ℝ} (ht : t ∈ Icc 0 R.duration) :
    firstAt R t = deriv (R.phaseAt t) ∧ secondAt R t = deriv (deriv (R.phaseAt t)) := by
  have j := lifted_jets R.F R.uniform (mem_univ (timeAt R t)) (R.phaseAt t) (R.phase_smooth ht) (R.lift_at ht)
  change turn R.F (timeAt R t) = _ ∧ bend R.F (timeAt R t) = _
  simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using j

private theorem joint_jets :
    Continuous (fun z : ℝ×ℝ => R.phaseAt z.2 z.1) ∧ Continuous (fun z : ℝ×ℝ => firstAt R z.2 z.1) ∧
    Continuous (fun z : ℝ×ℝ => secondAt R z.2 z.1) := by
  have ct : Continuous (timeAt R) := (unfold_continuous a b).comp R.continuous_clock
  have map : Continuous (fun z : ℝ×ℝ => (timeAt R z.2,z.1)) :=
    (ct.comp continuous_snd).prodMk continuous_fst
  have κ := R.F.curvature_joint_smooth.continuousOn
  have κs := R.F.curvatureGradient_joint_smooth.continuousOn
  have k := κ.comp_continuous map (fun _ => ⟨mem_univ _,mem_univ _⟩)
  have ks := κs.comp_continuous map (fun _ => ⟨mem_univ _,mem_univ _⟩)
  have ca : Continuous (fun z : ℝ×ℝ => (projIcc 0 R.duration R.positive.le z.2,z.1)) :=
    (continuous_projIcc.comp continuous_snd).prodMk continuous_fst
  have r : Continuous (fun z : ℝ×ℝ => R.metricAt z.2) := R.metric_continuous.comp continuous_snd
  exact ⟨Complex.continuous_re.comp (R.c.continuous.comp ca),r.mul k,(r.pow 2).mul ks⟩

/-- Strict spatially uniform angle, curvature and curvature-gradient margins persist
on a single positive native-time interval against a continuously varying reference. -/
theorem positive_jet_window (A V W : ℝ×ℝ → ℝ) (cA : Continuous A) (cV : Continuous V)
    (cW : Continuous W) (e₀ e₁ e₂ : ℝ)
    (initial : ∀ x ∈ Icc 0 period, |R.phaseAt 0 x-A (x,0)| < e₀ ∧
      |deriv (R.phaseAt 0) x-V (x,0)| < e₁ ∧ |deriv (deriv (R.phaseAt 0)) x-W (x,0)| < e₂) :
    ∃ h ∈ Ioc 0 R.duration, ∀ t ∈ Icc 0 h, ∀ x ∈ Icc 0 period,
      |R.phaseAt t x-A (x,t)| < e₀ ∧ |deriv (R.phaseAt t) x-V (x,t)| < e₁ ∧
      |deriv (deriv (R.phaseAt t)) x-W (x,t)| < e₂ := by
  let U : Set (ℝ×ℝ) := {z | |R.phaseAt z.2 z.1-A z| < e₀ ∧ |firstAt R z.2 z.1-V z| < e₁ ∧
    |secondAt R z.2 z.1-W z| < e₂}
  obtain ⟨p,v,w⟩ := joint_jets R
  have op : IsOpen U := (isOpen_lt (p.sub cA).abs continuous_const).inter
    ((isOpen_lt (v.sub cV).abs continuous_const).inter (isOpen_lt (w.sub cW).abs continuous_const))
  have at0 := jet_eq R (show (0:ℝ)∈Icc 0 R.duration from ⟨le_rfl,R.positive.le⟩)
  have mem := isCompact_Icc.mem_nhdsSet_prod_of_forall (s:=U) (l:=𝓝 (0:ℝ)) (fun x hx => by
    rw [←nhds_prod_eq]
    apply op.mem_nhds
    simpa only [U,mem_ofPred_eq,at0.1,at0.2] using initial x hx)
  obtain ⟨u,hu,v,hv,sub⟩ := Filter.mem_prod_iff.mp mem
  obtain ⟨δ,pos,window⟩ := Metric.mem_nhds_iff.mp hv
  refine ⟨min (δ/2) R.duration,⟨lt_min (by linarith) R.positive,min_le_right ..⟩,?_⟩
  intro t ht x hx
  have inside : t∈Icc 0 R.duration := ⟨ht.1,ht.2.trans (min_le_right ..)⟩
  have htδ : t < δ := lt_of_le_of_lt (ht.2.trans (min_le_left ..)) (by linarith)
  have hb : t ∈ Metric.ball (0:ℝ) δ := by simpa [Real.dist_eq,abs_of_nonneg ht.1] using htδ
  have hz : (x,t) ∈ U := sub ⟨subset_of_mem_nhdsSet hu hx,window hb⟩
  simpa only [U,mem_ofPred_eq,(jet_eq R inside).1,(jet_eq R inside).2] using hz

end MigrationGeometry.RestartDuhamel.OneSided.Realization
#print axioms MigrationGeometry.RestartDuhamel.OneSided.Realization.positive_jet_window
