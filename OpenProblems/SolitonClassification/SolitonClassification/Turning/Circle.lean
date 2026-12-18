import SolitonClassification.Paired.Theorem
import Mathlib.Analysis.Fourier.AddCircle

/-! # Integration and norms on the circle of length 2π -/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
open Real
open ClosedSimilarity.Paired
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Turning

/-- Arc length scaled to one angular revolution. -/
def tau : ℝ := 2*π

theorem tp : 0 < tau := two_pi_pos
theorem tl : 6.283 ≤ tau := by unfold tau; linarith [pi_gt_d4]
theorem tu : tau ≤ 6.2832 := by unfold tau; linarith [pi_lt_d4]

def av (f : ℝ → ℝ) := (∫ t in (0:ℝ)..tau, f t)/tau

theorem av_def (f : ℝ → ℝ) : (∫ t in (0:ℝ)..tau,f t) = tau * av f := by
  unfold av
  field_simp [tp.ne']

theorem av_eq {f g : ℝ → ℝ} (p : ∀ x, f x = g x) : av f = av g :=
  congrArg av (funext p)

theorem av_c (a : ℝ) : av (fun _ => a) = a := by
  simp only [av,intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  field_simp [tp.ne']

variable {f g : ℝ → ℝ}

theorem av_sm (a : ℝ) (f : ℝ → ℝ) : av (fun t => a*f t) = a*av f := by
  rw [av,intervalIntegral.integral_const_mul,av];ring

theorem av_ms (f : ℝ → ℝ) (a : ℝ) : av (fun t => f t*a) = av f*a := by
  rw [av,intervalIntegral.integral_mul_const,av];ring

theorem av_neg (f : ℝ → ℝ) : av (fun t => -(f t)) = -av f := by
  rw [av,intervalIntegral.integral_neg,av];ring

theorem av_add (cf : Continuous f) (cg : Continuous g) :
    av (fun t => f t+g t) = av f+av g := by
  rw [av,intervalIntegral.integral_add (cf.intervalIntegrable _ _) (cg.intervalIntegrable _ _)]
  unfold av;ring

theorem av_sub (cf : Continuous f) (cg : Continuous g) :
    av (fun t => f t-g t) = av f-av g := by
  rw [av,intervalIntegral.integral_sub (cf.intervalIntegrable _ _) (cg.intervalIntegrable _ _)]
  unfold av;ring

theorem av_le (cf : Continuous f) (cg : Continuous g) (p : ∀ t,f t ≤ g t) : av f ≤ av g :=
  div_le_div_of_nonneg_right (intervalIntegral.integral_mono_on tp.le
    (cf.intervalIntegrable _ _) (cg.intervalIntegrable _ _) (fun t _ => p t)) tp.le

theorem av_shift (p : Function.Periodic f tau) (a : ℝ) :
    av (fun t => f (t+a)) = av f := by
  unfold av
  rw [intervalIntegral.integral_comp_add_right,zero_add,add_comm tau,
    p.intervalIntegral_add_eq a 0,zero_add]

theorem av_cs (cf : Continuous f) (cg : Continuous g) :
    av (fun t => f t*g t)^2 ≤ av (fun t => f t^2)*av (fun t => g t^2) := by
  have k := LowBending.interval_integral_mul_sq_le cf cg tp.le
  rw [av_def,av_def,av_def] at k
  exact le_of_mul_le_mul_left (a:=(tau^2)) (by linarith only [k]) (sq_pos_of_pos tp)

theorem av_nn (f : ℝ → ℝ) : 0 ≤ av (fun t => f t^2) :=
  div_nonneg (intervalIntegral.integral_nonneg tp.le (fun _ _ => sq_nonneg _)) tp.le

theorem av_abs (cf : Continuous f) {a : ℝ} (p : ∀ t,|f t| ≤ a) :
    |av f| ≤ a := by
  apply abs_le.mpr
  constructor
  · simpa only [av_c] using av_le (continuous_const (y:=-a)) cf (fun t => (abs_le.mp (p t)).1)
  · simpa only [av_c] using av_le cf (continuous_const (y:=a)) (fun t => (abs_le.mp (p t)).2)

end ClosedSimilarity.Turning

namespace ClosedSimilarity.Turning

/-- Root mean square, as opposed to the unnormalised integral norm. -/
def rms (f : ℝ → ℝ) := √(av (fun t => f t^2))

def raw (f : ℝ → ℝ) := √(∫ t in (0:ℝ)..tau,f t^2)

variable {f g u v : ℝ → ℝ}

theorem rn (f : ℝ → ℝ) : 0 ≤ rms f := sqrt_nonneg _
theorem rsq (f : ℝ → ℝ) : rms f^2 = av (fun t => f t^2) := sq_sqrt (av_nn f)
theorem un (f : ℝ → ℝ) : 0 ≤ raw f := sqrt_nonneg _
theorem usq (f : ℝ → ℝ) : raw f^2 = (∫ t in (0:ℝ)..tau,f t^2) := by
  exact sq_sqrt (intervalIntegral.integral_nonneg tp.le (fun _ _ => sq_nonneg _))

theorem rscale (f : ℝ → ℝ) : raw f^2 = tau * rms f^2 := by
  rw [rsq,usq,av_def]

theorem r_cs (p : Continuous f) (q : Continuous g) :
    |av (fun t => f t*g t)| ≤ rms f*rms g := by
  apply abs_le_of_sq_le_sq _ (mul_nonneg (rn _) (rn _))
  rw [mul_pow,rsq,rsq]
  exact av_cs p q

theorem u_cs (p : Continuous f) (q : Continuous g) :
    |∫ t in (0:ℝ)..tau,f t*g t| ≤ raw f*raw g := by
  apply abs_le_of_sq_le_sq _ (mul_nonneg (un _) (un _))
  rw [mul_pow,usq,usq]
  exact LowBending.interval_integral_mul_sq_le p q tp.le

theorem r_abs (cf : Continuous f) {a : ℝ} (pa : 0 ≤ a) (p : ∀ t, |f t| ≤ a) :
    rms f ≤ a := by
  apply (sq_le_sq₀ (rn _) pa).mp
  rw [rsq]
  simpa only [av_c] using av_le (cf.fun_pow 2) (continuous_const (y:=a^2))
    (fun t => sq_le_sq.mpr ((p t).trans (le_abs_self a)))

theorem r_mul (cf : Continuous f) (cg : Continuous g) {a : ℝ} (pa : 0 ≤ a)
    (p : ∀ t, |g t| ≤ a*|f t|) : rms g ≤ a*rms f := by
  apply (sq_le_sq₀ (rn _) (mul_nonneg pa (rn _))).mp
  rw [mul_pow,rsq,rsq,←av_sm]
  apply av_le (cg.fun_pow 2) ((cf.fun_pow 2).const_mul _)
  intro t
  simpa only [sq_abs,mul_pow] using pow_le_pow_left₀ (abs_nonneg _) (p t) 2

theorem u_mul (cf : Continuous f) (cg : Continuous g) {a : ℝ} (pa : 0 ≤ a)
    (p : ∀ t, |g t| ≤ a*|f t|) : raw g ≤ a*raw f := by
  apply (sq_le_sq₀ (un _) (mul_nonneg pa (un _))).mp
  have h := pow_le_pow_left₀ (rn _) (r_mul cf cg pa p) 2
  rw [mul_pow] at h
  rw [mul_pow,rscale,rscale,mul_left_comm]
  exact mul_le_mul_of_nonneg_left h tp.le

theorem r_sub (cf : Continuous f) (cg : Continuous g) :
    rms (fun t => f t-g t)^2 =
      rms f^2+rms g^2-2*av (fun t => f t*g t) := by
  rw [rsq,rsq,rsq,←av_add (cf.fun_pow 2) (cg.fun_pow 2),←av_sm,
    ←av_sub ((cf.fun_pow 2).fun_add (cg.fun_pow 2)) ((cf.fun_mul cg).const_mul 2)]
  apply av_eq; intro x; ring

theorem r_tri (cf : Continuous f) (cg : Continuous g) :
    rms (fun t => f t-g t) ≤ rms f+rms g := by
  apply (sq_le_sq₀ (rn _) (add_nonneg (rn _) (rn _))).mp
  rw [r_sub cf cg]
  linarith only [(abs_le.mp (r_cs cf cg)).1]

theorem u_tri (cf : Continuous f) (cg : Continuous g) :
    raw (fun t => f t-g t) ≤ raw f+raw g := by
  apply (sq_le_sq₀ (un _) (add_nonneg (un _) (un _))).mp
  rw [usq]
  have e := r_sub cf cg
  rw [av_def,←rsq,e]
  have l := (abs_le.mp (u_cs cf cg)).1
  rw [av_def] at l
  linarith only [l,rscale f,rscale g]

theorem cont {f u : ℝ → ℝ} (df : ∀ x, HasDerivAt f (u x) x) : Continuous f :=
  continuous_iff_continuousAt.mpr (fun x => (df x).continuousAt)

theorem av_int (pf : Function.Periodic f tau)
    (df : ∀ x, HasDerivAt f (u x) x) (cu : Continuous u) : av u = 0 := by
  have p : f tau = f 0 := by simpa only [zero_add] using pf 0
  rw [av,intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => df x)
    (cu.intervalIntegrable _ _),p,sub_self,zero_div]

theorem av_parts (pf : Function.Periodic f tau) (pg : Function.Periodic g tau)
    (df : ∀ x, HasDerivAt f (u x) x) (dg : ∀ x, HasDerivAt g (v x) x)
    (cu : Continuous u) (cv : Continuous v) :
    av (fun t => u t*g t) + av (fun t => f t*v t) = 0 := by
  rw [←av_add (cu.fun_mul (cont dg)) ((cont df).fun_mul cv)]
  exact av_int (pf.mul pg) (fun x => (df x).mul (dg x))
    ((cu.fun_mul (cont dg)).fun_add ((cont df).fun_mul cv))

end ClosedSimilarity.Turning

#print axioms ClosedSimilarity.Turning.av_shift
#print axioms ClosedSimilarity.Turning.av_cs
#print axioms ClosedSimilarity.Turning.av_abs
#print axioms ClosedSimilarity.Turning.r_cs
#print axioms ClosedSimilarity.Turning.r_sub
#print axioms ClosedSimilarity.Turning.u_tri
#print axioms ClosedSimilarity.Turning.av_parts
