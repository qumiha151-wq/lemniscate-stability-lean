import SolitonClassification.Turning.Harmonics

/-! # The two spectral gap inequalities -/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
open Real
open ClosedSimilarity.Paired
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Turning

/-- Vanishing of both real moments in a frequency pair. -/
def orth (f : ℝ → ℝ) (n : ℤ) :=
  av (fun t => f t * co n t) = 0 ∧ av (fun t => f t * si n t) = 0

theorem orth.neg {f n} (o : orth f n) : orth f (-n) := by
  unfold orth
  simp only [co_neg,si_neg,mul_neg,av_neg,o.1,o.2,neg_zero,and_self]

theorem orth.zero {f} (o : av f = 0) : orth f 0 := by
  simp only [orth,co_z,si_z,mul_one,mul_zero,av_c,o,and_self]

theorem orth.vanish {f n} (o : orth f n) (cf : Continuous f) :
    fourierCoeffOn tp (fun t => (f t:ℂ)) n = 0 := by
  rw [fourierCoeffOn_eq_integral,sub_zero]
  have e (t : ℝ) : (fourier (-n) (t : AddCircle tau)) • (f t:ℂ) =
      ((f t * co n t:ℝ):ℂ) - ((f t * si n t:ℝ):ℂ)*Complex.I := by
    rw [smul_eq_mul,fourier_coe_apply]
    have z : (2:ℂ)*π*Complex.I*(-n:ℤ)*t/(tau:ℂ) = ↑(-(n:ℝ)*t)*Complex.I := by
      unfold tau
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
    rw [z,Complex.exp_ofReal_mul_I,neg_mul,cos_neg,sin_neg]
    unfold co si
    push_cast
    ring
  simp only [e]
  have p : Continuous (fun t => ((f t*co n t:ℝ):ℂ)) := by fun_prop
  have q : Continuous (fun t => ((f t*si n t:ℝ):ℂ)*Complex.I) := by fun_prop
  rw [intervalIntegral.integral_sub (p.intervalIntegrable _ _) (q.intervalIntegrable _ _),
    intervalIntegral.integral_mul_const,intervalIntegral.integral_ofReal,
    intervalIntegral.integral_ofReal,av_def,av_def,o.1,o.2]
  simp

end ClosedSimilarity.Turning

namespace ClosedSimilarity.Turning

def power (f : ℝ → ℝ) (n : ℤ) := ‖fourierCoeffOn tp (fun t => (f t:ℂ)) n‖^2

theorem spectrum {f : ℝ → ℝ} (cf : Continuous f) : HasSum (power f) (rms f^2) := by
  have c : Continuous (fun t => (f t:ℂ)) := by fun_prop
  have mem : MemLp (fun t => (f t:ℂ)) 2 (volume.restrict (Ioc 0 tau)) := by
    apply (memLp_two_iff_integrable_sq_norm c.aestronglyMeasurable).mpr
    exact ((c.norm.pow 2).intervalIntegrable 0 tau).1
  unfold power
  rw [rsq,av,div_eq_inv_mul]
  simpa only [sub_zero,smul_eq_mul,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    using hasSum_sq_fourierCoeffOn tp mem

private theorem mode_identity {L : ℝ} (lp : 0 < L) {f g : ℝ → ℂ}
    (per : f L = f 0) (df : ∀ s, HasDerivAt f (g s) s) (cg : Continuous g)
    {n : ℤ} (hn : n ≠ 0) :
    (2*Real.pi)^2 * (n:ℝ)^2 * ‖fourierCoeffOn lp f n‖^2 =
      L^2 * ‖fourierCoeffOn lp g n‖^2 := by
  have h := fourierCoeffOn_of_hasDerivAt lp hn (fun x _ => df x) (cg.intervalIntegrable _ _)
  rw [per,sub_self,mul_zero,zero_sub] at h
  have eqn := congrArg norm h
  simp only [norm_mul,norm_div,norm_one,norm_neg,Complex.norm_real,Real.norm_eq_abs,
    Complex.norm_I,mul_one,Complex.norm_intCast,abs_of_pos lp,abs_of_pos Real.pi_pos,
    Complex.ofReal_zero,sub_zero,Complex.norm_ofNat] at eqn
  have ht : (1:ℝ) ≤ |(n:ℝ)| := by exact_mod_cast Int.one_le_abs hn
  have prod : ‖fourierCoeffOn lp f n‖ * (2*Real.pi*|(n:ℝ)|) =
      L * ‖fourierCoeffOn lp g n‖ := by
    rw [eqn]
    field_simp [Real.pi_ne_zero, (by linarith : |(n:ℝ)| ≠ 0)]
  have sq := congrArg (fun t : ℝ => t^2) prod
  simp only [mul_pow,sq_abs] at sq
  linarith only [sq]

theorem power_d {f g : ℝ → ℝ}
    (pf : Function.Periodic f tau) (df : ∀ s, HasDerivAt f (g s) s) (cg : Continuous g)
    {n : ℤ} (hn : n ≠ 0) : (n:ℝ)^2*power f n = power g n := by
  have cf : Continuous (fun t => (g t:ℂ)) := by fun_prop
  have per : (f tau:ℂ) = f 0 := by simp only [show f tau = f 0 by simpa using pf 0]
  have e := mode_identity tp (f:=fun t => (f t:ℂ)) per
    (fun s => (df s).ofReal_comp) cf hn
  rw [mul_assoc] at e
  exact mul_left_cancel₀ (sq_pos_of_pos tp).ne' e

theorem modes {f g : ℝ → ℝ} (pf : Function.Periodic f tau)
    (df : ∀ s, HasDerivAt f (g s) s) (cg : Continuous g)
    (m : ℤ) (mn : 0 ≤ m) (low : ∀ n : ℤ, |n| < m → orth f n) :
    (m:ℝ)^2*rms f^2 ≤ rms g^2 := by
  refine hasSum_le ?_ ((spectrum (cont df)).mul_left ((m:ℝ)^2)) (spectrum cg)
  intro n
  by_cases l : |n| < m
  · unfold power
    rw [(low n l).vanish (cont df),norm_zero]
    norm_num
  have h : (m:ℝ) ≤ |(n:ℝ)| := by exact_mod_cast le_of_not_gt l
  have p := pow_le_pow_left₀ (show (0:ℝ) ≤ (m:ℝ) by exact_mod_cast mn) h 2
  rw [sq_abs] at p
  by_cases nz : n = 0
  · subst n
    have a : (m:ℝ)^2=0 := by norm_num at p; simp [p]
    rw [a,zero_mul]
    exact sq_nonneg _
  rw [←power_d pf df cg nz]
  exact mul_le_mul_of_nonneg_right p (sq_nonneg _)

end ClosedSimilarity.Turning

namespace ClosedSimilarity.Turning

variable {f g : ℝ → ℝ}

theorem gap_two (pf : Function.Periodic f tau) (df : ∀ t, HasDerivAt f (g t) t)
    (cg : Continuous g) (z : av f = 0) (l : orth f 1) : 4*rms f^2 ≤ rms g^2 := by
  have h := modes pf df cg 2 (by decide) (by
    intro n a
    rw [abs_lt] at a
    have e : n = 0 ∨ n = 1 ∨ n = -1 := by omega
    rcases e with e|e|e <;> subst n
    · exact orth.zero z
    · exact l
    · exact l.neg)
  norm_num at h; exact h

theorem gap_three (pf : Function.Periodic f tau) (df : ∀ t, HasDerivAt f (g t) t)
    (cg : Continuous g) (z : av f = 0) (l : orth f 1) (m : orth f 2) :
    9*rms f^2 ≤ rms g^2 := by
  have h := modes pf df cg 3 (by decide) (by
    intro n a
    rw [abs_lt] at a
    have e : n = 0 ∨ n = 1 ∨ n = -1 ∨ n = 2 ∨ n = -2 := by omega
    rcases e with e|e|e|e|e <;> subst n
    · exact orth.zero z
    · exact l
    · exact l.neg
    · exact m
    · exact m.neg)
  norm_num at h; exact h

theorem pythagoras (cf : Continuous f) (cg : Continuous g)
    (o : av (fun t => f t*g t)=0) :
    rms (fun t => f t+g t)^2 = rms f^2+rms g^2 := by
  rw [rsq,rsq,rsq]
  simp only [sq]
  av_ring
  rw [o,av_eq (f:=fun t => g t*f t) (g:=fun t => f t*g t) (fun _ => mul_comm _ _),o];ring

theorem pyth_sub (cf : Continuous f) (cg : Continuous g)
    (o : av (fun t => (f t-g t)*g t)=0) :
    rms f^2 = rms (fun t => f t-g t)^2+rms g^2 := by
  simpa only [sub_add_cancel] using pythagoras (cf.fun_sub cg) cg o

theorem band_cross (x a b : ℝ) (cf : Continuous f) (l : orth f 1) (m : orth f 2) :
    av (fun t => f t * band x a b t) = 0 := by
  unfold band
  av_ring
  rw [l.1,m.1,m.2];ring

end ClosedSimilarity.Turning

#print axioms ClosedSimilarity.Turning.orth.vanish
#print axioms ClosedSimilarity.Turning.power_d
#print axioms ClosedSimilarity.Turning.modes
#print axioms ClosedSimilarity.Turning.gap_two
#print axioms ClosedSimilarity.Turning.gap_three
#print axioms ClosedSimilarity.Turning.pyth_sub
#print axioms ClosedSimilarity.Turning.band_cross
