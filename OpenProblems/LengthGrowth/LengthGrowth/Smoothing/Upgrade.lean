import LengthGrowth.Smoothing.JetFamily

/-! # From a single integral limit to uniform limits at every order -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff
open LengthGrowth LengthGrowth.ActualFlow
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

namespace LengthGrowth.Smoothing


theorem l1_sqrt {f : ℝ → ℝ} (cf : Continuous f) :
    (∫ x in (0:ℝ)..1, |f x|) ≤ √(∫ x in (0:ℝ)..1,f x^2) := by
  have j := abs_cs cf (continuous_const (y:=(1:ℝ)))
  simp only [abs_one,mul_one,one_pow,intervalIntegral.integral_const,sub_zero,smul_eq_mul] at j
  exact le_sqrt_of_sq_le j

namespace Family
variable (u : Family)

theorem uniform_bound (i : ℕ) (t : ℝ) {x : ℝ} (hx : x∈Icc (0:ℝ) 1) :
    |u.f t i x| ≤ √(u.energy i t)+√(u.energy (i+1) t) := by
  have b := (mean_gap (u.d t i) (u.c t _) hx).trans (l1_sqrt (u.c t _))
  have a := (intervalIntegral.abs_integral_le_integral_abs (a:=(0:ℝ)) zero_le_one).trans
    (l1_sqrt (u.c t i))
  rw [abs_le]
  unfold energy
  constructor <;> linarith only [(abs_le.mp b).1,(abs_le.mp b).2,(abs_le.mp a).1,(abs_le.mp a).2]

theorem sup_bounds (ctrl : u.Controlled) (i : ℕ) :
    ∃ M : ℝ,0<M ∧ ∀ᶠ t in atTop,∀ x∈Icc (0:ℝ) 1,|u.f t i x| ≤ M := by
  obtain ⟨M,m⟩ := ctrl i
  obtain ⟨N,n⟩ := ctrl (i+1)
  refine ⟨√M+√N+1,by positivity,?_⟩
  filter_upwards [m,n] with t hm hn
  intro x hx
  exact (u.uniform_bound i t hx).trans ((add_le_add (sqrt_le_sqrt hm)
    (sqrt_le_sqrt hn)).trans (le_add_of_nonneg_right zero_le_one))

theorem energy_limit (ctrl : u.Controlled) (zero : Tendsto (u.energy 0) atTop (𝓝 0))
    (i : ℕ) : Tendsto (u.energy i) atTop (𝓝 0) := by
  induction i with
  | zero => exact zero
  | succ i ih =>
    obtain ⟨M,m⟩ := ctrl (i+2)
    have h := (ih.mul_const M).sqrt
    rw [zero_mul,sqrt_zero] at h
    refine squeeze_zero' (Eventually.of_forall (u.nn _)) ?_ h
    filter_upwards [m] with t ht
    exact le_sqrt_of_sq_le ((u.convex i t).trans (mul_le_mul_of_nonneg_left ht (u.nn i t)))

theorem smooth_limit (ctrl : u.Controlled) (zero : Tendsto (u.energy 0) atTop (𝓝 0))
    (i : ℕ) : TendstoUniformlyOn (fun t => u.f t i) (fun _ => 0) atTop (Icc 0 1) := by
  have h := (u.energy_limit ctrl zero i).sqrt.add (u.energy_limit ctrl zero (i+1)).sqrt
  rw [sqrt_zero,add_zero] at h
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε ep
  filter_upwards [h.eventually_lt_const ep] with t ht
  intro x hx
  rw [dist_zero_left,Real.norm_eq_abs]
  exact (u.uniform_bound i t hx).trans_lt ht

end Family

theorem bending_of_comparison (c : ForwardImmersion) (v : Family) (ctrl : v.Controlled)
    (lim : Tendsto (((Family.ofCurve c).diff v).energy 0) atTop (𝓝 0)) :
    ∃ B : ℝ,∀ᶠ t in atTop,2*c.normalizedProduct t≤B := by
  let u := Family.ofCurve c
  obtain ⟨M,m⟩ := ctrl 0
  refine ⟨2*M+2,?_⟩
  filter_upwards [eventually_ge_atTop 0,m,lim.eventually_le_const zero_lt_one] with t ht a b
  have z := v.diff_sq (v.diff u) 0 t
  have eq : (v.diff (v.diff u)).energy 0 t=u.energy 0 t := by
    simp only [Family.energy,Family.diff,sub_sub_cancel]
  have rev : (v.diff u).energy 0 t=(u.diff v).energy 0 t := by
    simp only [Family.energy,Family.diff,Pi.sub_apply]
    apply intervalIntegral.integral_congr
    intro x _
    dsimp only
    ring
  rw [eq,rev] at z
  rw [←Q_zero c t,Q_eq c _ ht]
  change u.energy 0 t ≤ _
  change (u.diff v).energy 0 t ≤ 1 at b
  linarith only [z,a,b]

/-- Integral convergence to a controlled family suffices even when
the phase is chosen separately at every time. -/
theorem smooth_compare (c : ForwardImmersion) (hf : c.IsNormalFEF)
    (v : Family) (ctrl : v.Controlled)
    (lim : Tendsto (((Family.ofCurve c).diff v).energy 0) atTop (𝓝 0))
    (i : ℕ) : TendstoUniformlyOn (fun t =>
      iteratedDeriv i ((Family.ofCurve c).f t 0)-iteratedDeriv i (v.f t 0))
      (fun _ => 0) atTop (Icc 0 1) := by
  obtain ⟨B,cap⟩ := bending_of_comparison c v ctrl lim
  simp_rw [Family.it]
  exact Family.smooth_limit _ (Family.diff_controlled _
    _ (Family.curve_controlled c hf cap) ctrl) lim i

end LengthGrowth.Smoothing

#print axioms LengthGrowth.Smoothing.smooth_compare
