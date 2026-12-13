import Migration.ContinuationExtend
import Migration.ContinuationEnvelope
import Migration.ContinuationEnergyCap

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
namespace MigrationGeometry.RestartDuhamel.AngleRecovery
open PhysicalModes
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

private theorem jet_reference {f g : ℝ → ℝ} (sf : ContDiff ℝ ∞ f)
    (sg : ContDiff ℝ ∞ g) (j : ℕ) :
    jetEn j f ≤ 2 * jetEn j (f-g) + 2 * jetEn j g := by
  have c := smooth_jet (sf.sub sg) j
  have b := smooth_jet sg j
  have i : IntervalIntegrable (fun x => 2 * (iteratedDeriv j (f-g) x)^2) volume 0 period :=
    (continuous_const.mul (c.pow 2)).intervalIntegrable ..
  have k : IntervalIntegrable (fun x => 2 * (iteratedDeriv j g x)^2) volume 0 period :=
    (continuous_const.mul (b.pow 2)).intervalIntegrable ..
  have h := intervalIntegral.integral_mono_on (μ:=volume) period_pos.le
    (f:=fun x => (iteratedDeriv j f x)^2)
    (g:=fun x => 2 * (iteratedDeriv j (f-g) x)^2 + 2 * (iteratedDeriv j g x)^2)
    (((smooth_jet sf j).pow 2).intervalIntegrable 0 period) (i.add k)
    (fun x _ => by
      rw [subtract_jet sf sg]
      nlinarith only [sq_nonneg (iteratedDeriv j f x - 2*iteratedDeriv j g x)])
  rw [intervalIntegral.integral_add i k,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at h
  exact h

private def scheduleError (B R t r s d : ℝ) :=
  t*(4*R^4*logScale B t r s (Real.sqrt (amp B t*d)))

private theorem scheduleError_mono {B R t H r s d : ℝ} (hb : 1 ≤ B)
    (ht : t ∈ Icc 0 H) (hd : 0 ≤ d) :
    scheduleError B R t r s d ≤ scheduleError B R H r s d := by
  have bp : 0 ≤ B := zero_le_one.trans hb
  have ht' := ht.1
  have hp := period_pos
  have a := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (amp_mono hb ht.2) hd)
  unfold scheduleError logScale
  have hH := ht.1.trans ht.2
  refine mul_le_mul ht.2 (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (div_le_div_of_nonneg_right ?_ hp.le)) (by positivity)) (by positivity) hH
  refine mul_le_mul ht.2 (Real.sqrt_le_sqrt ?_) (by positivity) hH
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) a 2) (by norm_num)) (by positivity)

private theorem scheduleError_small {r H B R e : ℝ} (hr : 0 < r) (he : 0 < e) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s d : ℝ, |s-r| < δ → 0 ≤ d → d < δ →
      scheduleError B R H r s d < e := by
  let F := fun x : ℝ × ℝ => scheduleError B R H r x.1 x.2
  have c : ContinuousAt F (r,0) := by
    have cl : ContinuousAt (fun x : ℝ × ℝ => Real.log x.1) (r,0) :=
      continuousAt_fst.log hr.ne'
    unfold F scheduleError logScale
    fun_prop
  have z : F (r,0) = 0 := by simp [F,scheduleError,logScale]
  obtain ⟨δ,hδ,test⟩ := Metric.continuousAt_iff.mp c e he
  refine ⟨δ,hδ,?_⟩
  intro s d ds hd dd
  have h := test (x:=(s,d)) (by
    rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq]
    exact ⟨ds, by simpa [abs_of_nonneg hd] using dd⟩)
  rw [z,Real.dist_eq,sub_zero] at h
  exact (le_abs_self _).trans_lt h

theorem launch_to_time {f : ℝ → ℝ} (pf : Function.Periodic f period)
    (sf : ContDiff ℝ ∞ f) {s T : ℝ} (hs : 0 < s) (cl : ClosedAngle s f)
    (ht : 0 < T) : ∃ k ψ, 0 ≤ k ∧ PhasePath k ψ ∧ ψ 0 = f ∧ runTime s ψ k = T := by
  obtain ⟨δ,hδ,launch⟩ := uniform_launch (norm_nonneg (realData f pf sf))
  obtain ⟨χ,old,start⟩ := launch f pf sf le_rfl
  obtain ⟨u,ψ,hu,q,eq,reach⟩ := old.extend hδ hs (by rwa [start]) ht
  have hu' := hδ.le.trans hu
  obtain ⟨k,hk,rk⟩ := intermediate_value_Icc hu' (q.clock_cont s).continuousOn
    (show T ∈ Icc (runTime s ψ 0) (runTime s ψ u) from ⟨by simpa using ht.le,reach⟩)
  exact ⟨k,ψ,hk.1,q.shorten hk.2,(eq 0 ⟨le_rfl,hδ.le⟩).trans start,rk⟩

variable {H : ℝ} {θ : ℝ → ℝ → ℝ}

/-- A common native lifespan and continuous clock endpoint for closed initial
data in an energy neighbourhood.  No higher jet bound is part of the input. -/
theorem PhasePath.schedule_energy (p : PhasePath H θ) (hH : 0 < H)
    {r ε₀ : ℝ} (hr : 0 < r) (he : 0 < ε₀) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {s : ℝ} {f : ℝ → ℝ}, Function.Periodic f period →
      ContDiff ℝ ∞ f → ClosedAngle s f → 0 < s → |s-r| < ε →
      phaseEnergy (f-θ 0) < ε → ∃ ψ, PhasePath H ψ ∧ ψ 0 = f ∧
        |runTime s ψ H-runTime r θ H| < ε₀ := by
  let T := runTime r θ H + 1
  have te : runTime r θ H ≤ T := le_add_of_nonneg_right zero_le_one
  have tp : 0 < T := by
    have nt := p.clock_mono r hH.le
    rw [runTime_zero] at nt
    exact add_pos_of_nonneg_of_pos nt zero_lt_one
  let Y := 4 + 2*(jetEn 1 (θ 0) + jetEn 2 (θ 0))
  have nr := jetEn_nonneg 1 (θ 0)
  have nr' := jetEn_nonneg 2 (θ 0)
  let E := Y/(r/2)
  have ep : 0 ≤ E := by unfold E Y; positivity
  have yr : jetEn 2 (θ 0) ≤ Y := by unfold Y; linarith only [nr,nr']
  have Er : jetEn 1 (θ 0) ≤ E*r := by
    calc
      _ ≤ Y := by unfold Y; linarith only [nr,nr']
      _ = E*(r/2) := (div_mul_cancel₀ Y (by positivity : r/2≠0)).symm
      _ ≤ E*r := mul_le_mul_of_nonneg_left (by linarith only [hr]) ep
  let L := r+1
  let B := jetCeiling E L Y T
  let R := L+(E^3/period)*T
  have hb : 1 ≤ B := jetCeiling_ge .. 
  have lr : r ≤ L := le_add_of_nonneg_right zero_le_one
  obtain ⟨δ,hδ,test⟩ := scheduleError_small (H:=H) (B:=B) (R:=R)
    hr (lt_min he zero_lt_one)
  refine ⟨min δ (min 1 (r/2)), by positivity, ?_⟩
  intro s f pf sf cl hs ds df
  obtain ⟨ds₁,ds'⟩ := lt_min_iff.mp ds
  obtain ⟨df₁,df'⟩ := lt_min_iff.mp df
  have ls : s ≤ L := by
    unfold L
    linarith only [(abs_lt.mp (lt_min_iff.mp ds').1).2]
  have es : r/2 ≤ s := by linarith only [(abs_lt.mp (lt_min_iff.mp ds').2).1]
  have fd := phaseEnergy_controls (f:=f-θ 0) (sf.sub (p.smooth 0)) (pf.sub (p.periodic 0))
  have cap : jetEn 1 f + jetEn 2 f ≤ Y := by
    unfold Y
    linarith only [fd,(lt_min_iff.mp df').1, jet_reference sf (p.smooth 0) 1,
      jet_reference sf (p.smooth 0) 2]
  obtain ⟨k,ψ,hk,q,start,eq⟩ := launch_to_time pf sf hs cl tp
  have ys : jetEn 2 (ψ 0) ≤ Y := by rw [start]; linarith only [cap,jetEn_nonneg 1 f]
  have Es : jetEn 1 (ψ 0) ≤ E*s := by
    rw [start]
    calc
      _ ≤ Y := by linarith only [cap,jetEn_nonneg 2 f]
      _ = E*(r/2) := (div_mul_cancel₀ Y (by positivity : r/2≠0)).symm
      _ ≤ E*s := mul_le_mul_of_nonneg_left es ep
  have close (t : ℝ) (ht : t ∈ Icc 0 H) (ht' : t ∈ Icc 0 k) :
      |runTime s ψ t-runTime r θ t| < min ε₀ 1 := by
    have tr := (p.clock_mono r ht.2).trans te
    have ts := (q.clock_mono s ht'.2).trans eq.le
    have e : |runTime s ψ t-runTime r θ t| ≤
        scheduleError B R t s r (phaseEnergy (ψ 0-θ 0)) :=
      (q.error_envelope p hs hr ht' ht hb (q.metric_ceiling hs ep ls Es ht' ts)
        (p.metric_ceiling hr ep lr Er ht tr) (q.jet_ceiling hs ep ls Es ys ht' ts)
        (p.jet_ceiling hr ep lr Er yr ht tr)).2.2
    rw [start] at e
    apply (e.trans (scheduleError_mono hb ht (phaseEnergy_nonneg _))).trans_lt
    have diff := test s _ ds₁ (phaseEnergy_nonneg _) df₁
    unfold scheduleError logScale at diff ⊢
    rwa [abs_sub_comm (Real.log s) (Real.log r)]
  have reach : H ≤ k := by
    by_contra! before
    have short := (lt_min_iff.mp (close k ⟨hk,before.le⟩ ⟨hk,le_rfl⟩)).2
    rw [eq] at short
    unfold T at short
    linarith only [(abs_lt.mp short).2,p.clock_mono r before.le]
  exact ⟨ψ,q.shorten reach,start,(lt_min_iff.mp
    (close H ⟨hH.le,le_rfl⟩ ⟨hH.le,reach⟩)).1⟩

end MigrationGeometry.RestartDuhamel.AngleRecovery
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.PhasePath.schedule_energy
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.launch_to_time
