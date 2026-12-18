import SolitonClassification.Turning.Wave

/-! # From residual force to a global bound -/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
open Real
open ClosedSimilarity.Paired
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Turning

/-- Periodic curvature with its first two arclength derivatives. -/
structure Jet (k v a : ℝ → ℝ) : Prop where
  pk : Function.Periodic k tau
  dk : ∀ t, HasDerivAt k (v t) t
  dv : ∀ t, HasDerivAt v (a t) t
  ca : Continuous a

def ball (k a : ℝ → ℝ) :=
  rms (force k a)^2 ≤ rms k^2/2 * av (fun t => k t * force k a t)

namespace Jet
variable {k v a : ℝ → ℝ} (z : Jet k v a)
include z

theorem ck : Continuous k := cont z.dk
theorem cv : Continuous v := cont z.dv
theorem pv : Function.Periodic v tau := period_d z.pk z.dk
theorem pa : Function.Periodic a tau := period_d z.pv z.dv

theorem pr : Function.Periodic (residual k a) tau := by
  intro t;unfold residual force;rw [z.pa t,z.pk t]

theorem sub {l u b : ℝ → ℝ} (y : Jet l u b) :
    Jet (fun t => k t-l t) (fun t => v t-u t) (fun t => a t-b t) :=
  ⟨z.pk.sub y.pk,fun t => (z.dk t).sub (y.dk t),fun t => (z.dv t).sub (y.dv t),
    z.ca.fun_sub y.ca⟩

end Jet

theorem wave_jet : Jet wave slope accel := ⟨wave_p,wave_d,slope_d,accel_c⟩

end ClosedSimilarity.Turning

namespace ClosedSimilarity.Turning

theorem Jet.force_bound {k v a : ℝ → ℝ} (z : Jet k v a) (b : ball k a)
    (cap : (∫ t in (0:ℝ)..tau,k t^2) ≤ 18) : raw (residual k a) ≤ 3.06 := by
  let f := force k a
  have c : Continuous f := force_c z.ck z.ca
  have l : tau*rms k^2 ≤ 18 := by rwa [←rscale,usq]
  have i : 0 ≤ av (fun t => k t*f t) := by
    rcases (rn k).eq_or_lt with h|h
    · have s := r_cs z.ck c
      rw [←h,zero_mul,abs_nonpos_iff] at s
      exact s.ge
    · by_contra! e
      exact (sq_nonneg (rms f)).not_gt (b.trans_lt
        (mul_neg_of_pos_of_neg (div_pos (sq_pos_of_pos h) two_pos) e))
  have j : rms f^2 ≤ 1.44*av (fun t => k t*f t) :=
    b.trans (mul_le_mul_of_nonneg_right (by linarith only [budget l]) i)
  have e : rms (residual k a)^2 ≤ 0.72^2*rms k^2 := by
    have p := r_sub c (z.ck.const_mul (0.72:ℝ))
    have m : rms (fun t => 0.72*k t)^2=0.72^2*rms k^2 := by
      rw [rsq,rsq,←av_sm];apply av_eq;intro t;ring
    rw [m,av_right,av_eq (f:=fun t => f t*k t) (g:=fun t => k t*f t)
      (fun _ => mul_comm _ _)] at p
    change rms (fun t => f t-0.72*k t)^2 ≤ _
    linarith only [p,j]
  apply (sq_le_sq₀ (un _) (by norm_num)).mp
  rw [rscale]
  linarith only [mul_le_mul_of_nonneg_left e tp.le,l]

end ClosedSimilarity.Turning

namespace ClosedSimilarity.Turning

theorem periodic_max {k : ℝ → ℝ} (p : Function.Periodic k tau) (c : Continuous k) :
    ∃ s : ℝ, ∀ t, |k t| ≤ |k s| := by
  obtain ⟨s,_,q⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr tp.le)
    (f:=fun t => |k t|) c.abs.continuousOn
  refine ⟨s,fun t => ?_⟩
  obtain ⟨x,i,e⟩ := p.exists_mem_Ico tp t 0
  rw [zero_add] at i
  rw [e];exact q (Ico_subset_Icc_self i)

namespace Jet
variable {k v a : ℝ → ℝ} (z : Jet k v a)
include z

theorem by_parts : raw v^2 ≤ raw k*raw a := by
  have p := av_parts z.pk z.pv z.dk z.dv z.cv z.ca
  have q := (abs_le.mp (u_cs z.ck z.ca)).1
  rw [av_def] at q
  rw [usq,av_def]
  simp only [sq]
  linarith only [q,congrArg (fun x => tau*x) p]

theorem primitive_square (s : ℝ) :
    av (fun t => (t-tau/2)*(2*k (t+s)*v (t+s))) = k s^2-rms k^2 := by
  let f (t : ℝ) := k t^2-rms k^2
  have p : Function.Periodic f tau := by intro t; unfold f;rw [z.pk t]
  have c := z.ck
  have d := z.cv
  have r (t : ℝ) : HasDerivAt f (2*k t*v t) t := by
    apply (((z.dk t).pow 2).sub_const (rms k^2)).congr_deriv
    norm_num
  have m : av f = 0 := by
    unfold f;rw [av_sub (c.fun_pow 2) continuous_const,av_c,rsq,sub_self]
  exact weighted_mean (g:=fun t => 2*k t*v t) p r (by fun_prop) m s

end Jet

end ClosedSimilarity.Turning

namespace ClosedSimilarity.Turning

theorem av_le_on {f g : ℝ → ℝ} (cf : Continuous f) (cg : Continuous g)
    (p : ∀ t ∈ Icc (0:ℝ) tau,f t ≤ g t) : av f ≤ av g :=
  div_le_div_of_nonneg_right (intervalIntegral.integral_mono_on tp.le
    (cf.intervalIntegrable _ _) (cg.intervalIntegrable _ _) p) tp.le

theorem weight_rms {k : ℝ → ℝ} (c : Continuous k) :
    rms (fun t => (t-tau/2)*(2*k t)) ≤ tau*rms k := by
  apply (sq_le_sq₀ (rn _) (mul_nonneg tp.le (rn _))).mp
  rw [rsq,mul_pow,rsq,←av_sm]
  apply av_le_on (by fun_prop) (by fun_prop)
  intro t ht
  have q : |2*(t-tau/2)| ≤ tau := by rw [abs_le];constructor <;> linarith [ht.1,ht.2]
  have e := pow_le_pow_left₀ (abs_nonneg _) q 2
  rw [sq_abs] at e
  linarith only [mul_le_mul_of_nonneg_right e (sq_nonneg (k t))]

theorem raw_product (f g : ℝ → ℝ) :
    tau*rms f*rms g = raw f*raw g := by
  apply (sq_eq_sq₀ (mul_nonneg (mul_nonneg tp.le (rn _)) (rn _))
    (mul_nonneg (un _) (un _))).mp
  rw [mul_pow,mul_pow,mul_pow,rscale,rscale];ring

namespace Jet
variable {k v a : ℝ → ℝ} (z : Jet k v a)
include z

theorem coarse (s : ℝ) : k s^2 ≤ rms k^2+raw k*raw v := by
  have ck := z.ck
  have cv := z.cv
  have p : Continuous (fun t => k (t+s)) := by fun_prop
  have q : Continuous (fun t => v (t+s)) := by fun_prop
  have i := (abs_le.mp (r_cs (f:=fun t => (t-tau/2)*(2*k (t+s))) (by fun_prop) q)).2
  have j := i.trans (mul_le_mul_of_nonneg_right (weight_rms p) (rn _))
  rw [rms_shift z.pk,rms_shift z.pv,raw_product] at j
  simp only [mul_assoc] at j
  have e := z.primitive_square s
  simp only [mul_assoc] at e
  linarith only [e,j]

end Jet

end ClosedSimilarity.Turning

#print axioms ClosedSimilarity.Turning.Jet.pr
#print axioms ClosedSimilarity.Turning.Jet.sub
#print axioms ClosedSimilarity.Turning.wave_jet
#print axioms ClosedSimilarity.Turning.Jet.force_bound
#print axioms ClosedSimilarity.Turning.periodic_max
#print axioms ClosedSimilarity.Turning.Jet.by_parts
#print axioms ClosedSimilarity.Turning.Jet.primitive_square
#print axioms ClosedSimilarity.Turning.weight_rms
#print axioms ClosedSimilarity.Turning.raw_product
#print axioms ClosedSimilarity.Turning.Jet.coarse
