import Migration.Carrier.WaveFlow.SignedEvolution

/-! # Classical evolution, spatial derivatives and the initial translation -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace WaveFlow

section
open Frequency
open scoped BoundedContinuousFunction
variable {m n : ℤ} {j k : ℕ} {a b c x y z t s r : ℝ}
variable {f g : Line} {u v : Waves}

theorem fall_rate (ht : 0<t) :
    HasDerivAt (fun s => (fall s:ℂ)) (-(1/2:ℂ) * (fall t:ℂ)) t := by
  have h : (fun s => (fall s:ℂ)) =ᶠ[𝓝 t] fun s => (Real.exp (-(1/2)*s):ℂ) := by
    filter_upwards [lt_mem_nhds ht] with s hs
    rw [fall_eq (le_of_lt hs),show -(1/2)*s = -s/2 by ring]
  apply ((envelope_deriv (-(1/2)) t).congr_of_eventuallyEq h).congr_deriv
  rw [h.eq_of_nhds]
  push_cast
  ring

theorem carrier_time (n : ℤ) (j : ℕ) (x : ℝ) (ht : 0<t) :
    HasDerivAt (fun s => carrier n j s x) (-(1/2:ℂ)*carrier n j t x) t := by
  apply ((((fall_rate ht).mul_const _).mul_const _).mul_const _).congr_deriv
  unfold carrier
  ring

def Dynamics (u v : Waves) : Prop :=
  ∀ (n : ℤ) (t : ℝ), 0<t → HasDerivAt (fun s => u n s) (v n t + (1/2:ℂ)*u n t) t

theorem Dynamics.read_time (h : Dynamics u v) (j : ℕ) (x : ℝ) (ht : 0<t) :
    HasDerivAt (fun s => read j s x u) (read j t x v) t := by
  have d := hasDerivAt_tsum_of_isPreconnected
    (g:=fun n s => carrier n j s x * u n s)
    (g':=fun n s => carrier n j s x * v n s)
    ((absolute v).mul_left (j.factorial:ℝ)) isOpen_Ioi isPreconnected_Ioi
    (fun n y hy => ((carrier_time n j x hy).mul (h n y hy)).congr_deriv (by ring))
    (fun n y _ => (mono_bound j y x n (v n)).trans <| mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (by positivity) (fall_le y)) (norm_nonneg _))
    (mem_Ioi.mpr ht) (read_sum j t x u).summable (mem_Ioi.mpr ht)
  rw [(read_sum j t x v).tsum_eq] at d
  exact d.congr_of_eventuallyEq (Eventually.of_forall fun y => (read_sum j y x u).tsum_eq.symm)

theorem Dynamics.jet_time (h : Dynamics u v) (j : ℕ) (x : ℝ) (ht : 0<t) :
    HasDerivAt (fun s => jet j s x u) (jet j t x v) t :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (h.read_time j x ht)

namespace Law

theorem dynamics (L : Law) (u : Waves) :
    Dynamics (L.run u) (u - L.sign • (L.lift L.order le_rfl u)) := by
  intro n t ht
  simp only [pow_zero,one_mul,lp.coeFn_sub,Pi.sub_apply,BoundedContinuousFunction.sub_apply,
    lp.coeFn_smul,Pi.smul_apply,BoundedContinuousFunction.smul_apply,lift_apply,Complex.real_smul]
  apply (solve_rate (L.rate_ne n) (u n) ht).congr_deriv
  rw [rate,Complex.ofReal_sub,symbol]
  push_cast
  ring

theorem equation (L : Law) (j : ℕ) (u : Waves) (x : ℝ) (ht : 0<t) :
    HasDerivAt (fun s => jet j s x (L.run u))
      (jet j t x u - L.sign * jet (j+L.order) t x (L.run u)) t := by
  apply ((L.dynamics u).jet_time j x ht).congr_deriv
  rw [map_sub,map_smul,smul_eq_mul,jet_eq j _ _ (L.lift _ _ _),jet_eq (j+L.order),lift_read]

end Law

end

/-! ## The zero-frequency shift and spatial decay -/

section
open Frequency
open scoped BoundedContinuousFunction
variable {m n : ℤ} {j k : ℕ} {a b c x y z t s r : ℝ}
variable {f g : Line} {u v : Waves}

theorem joint_jet (j : ℕ) (u : Waves) : Continuous (fun y : ℝ × ℝ => jet j y.1 y.2 u) :=
  Complex.continuous_re.comp (read_cont j u)

theorem slice_jet (j : ℕ) (u : Waves) (t : ℝ) : Continuous (fun x => jet j t x u) :=
  continuous_iff_continuousAt.mpr fun x => (jet_deriv j t x u).continuousAt

theorem jet_period (j : ℕ) (u : Waves) (t : ℝ) :
    Function.Periodic (fun x => jet j t x u) (2*π) := fun x =>
  congrArg Complex.re (read_periodic j t u x)

theorem fall_limit : Tendsto fall atTop (𝓝 0) := by
  apply (Real.tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.atBot_div_const (by norm_num : (0:ℝ)<2))).congr'
  filter_upwards [eventually_ge_atTop 0] with s hs
  exact (fall_eq hs).symm

theorem jet_limit (u : Waves) (j : ℕ) (x : ℝ) :
    Tendsto (fun t => jet j t x u) atTop (𝓝 0) := by
  apply squeeze_zero_norm (fun t => (Real.norm_eq_abs _).le.trans (jet_bound j t x u))
  simpa using (fall_limit.mul_const (j.factorial:ℝ)).mul_const ‖u‖

namespace Law

theorem nonzero_start {L : Law} (h : L ≠ .reverse) (u : Waves) (k : n≠0) :
    L.run u n 0 = 0 := by
  rw [run_apply,solve_start (pos_freq h k)]

theorem initial {L : Law} (h : L ≠ .reverse) (u : Waves) (x : ℝ) :
    view 0 x (L.run u) = view 0 0 (L.run u) := by
  unfold view
  rw [jet_eq,jet_eq]
  apply congrArg Complex.re
  apply (read_sum ..).unique
  apply (read_sum ..).congr_fun
  intro n
  by_cases k : n=0
  · simp [k,carrier,tone_zero]
  rw [nonzero_start h u k,mul_zero,mul_zero]

theorem start_flat {L : Law} (h : L ≠ .reverse) (u : Waves) (x : ℝ) (hj : 0<j) :
    jet j 0 x (L.run u) = 0 := by
  have d : read j 0 x (L.run u) = 0 := by
    apply (read_sum ..).unique
    apply hasSum_zero.congr_fun
    intro n
    by_cases k : n=0
    · simp [k,carrier,ξ,zero_pow hj.ne']
    rw [nonzero_start h u k,mul_zero]
  rw [jet_eq,d,Complex.zero_re]

end Law

end

end WaveFlow

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.WaveFlow.Dynamics.read_time
#print axioms MigrationGeometry.Carrier.WaveFlow.Law.equation
#print axioms MigrationGeometry.Carrier.WaveFlow.jet_limit
#print axioms MigrationGeometry.Carrier.WaveFlow.Law.initial
#print axioms MigrationGeometry.Carrier.WaveFlow.Law.start_flat
