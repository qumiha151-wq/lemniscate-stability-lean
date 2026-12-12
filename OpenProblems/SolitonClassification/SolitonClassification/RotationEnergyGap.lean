import SolitonClassification.ZeroTurnScalarPolynomial

/-! Scalar part of the reflection argument for a centered rotation.

The data below stand for the norms, projections, and bilinear integrals
on one unit-length returning arc. The spectral and geometric identities
used as inputs are stated explicitly. In particular no bound on the
rotation parameter is assumed. -/

noncomputable section
open Real
namespace ClosedSimilarity.BernAdj.RotationEnergy

/-- Suppression of the first sine coefficient of the odd derivative,
from the imaginary closure estimate and the cosine tail gap. -/
theorem projection {a m t p : ℝ}
    (tail : 0 ≤ t) (triangle : m ≤ |a| + t)
    (closure : 0.563 * |a| ≤ 0.128 * t + 0.06 * m)
    (gap : 4*π*t ≤ p) : 2*π*|a| ≤ 0.19*p := by
  have h : 0.503 * |a| ≤ 0.188 * t := by linarith
  linarith only [mul_le_mul_of_nonneg_left h pi_pos.le, gap, mul_nonneg pi_pos.le tail]

/-- Converting the spectral gap and the small first projection to a
bound for the even part of the angle, formula (5). -/
theorem even_angle {a m t p : ℝ} (pp : 0 ≤ p) (norm : m^2 = a^2 + t^2)
    (spectrum : (2*π*a)^2 + (4*π*t)^2 ≤ p^2)
    (mode : 2*π*|a| ≤ 0.19*p) :
    m ≤ 0.0839 * p := by
  have mq := pow_le_pow_left₀ (by positivity) mode 2
  rw [mul_pow,sq_abs] at mq
  have hh : 16*π^2*m^2 ≤ (1 + 3 * (0.19:ℝ)^2) * p^2 := by
    rw [norm]
    linarith only [spectrum,mq]
  have hpi := pow_le_pow_left₀ (by norm_num) pi_gt_d4.le 2
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [hh,mul_le_mul_of_nonneg_right hpi (sq_nonneg m),sq_nonneg p]

/-- The two geometric bounds in formula (2), including the positive
lower bound on the norm of the tangential support. -/
theorem support_ratio {r h E : ℝ} (rp : 0 ≤ r)
    (bending : E ≤ 9*π) (cs : 1 ≤ E*h^2)
    (moment : h^2 + r^2 ≤ r / √3) :
    0.0695 < r ∧ h ≤ 2.71 * r := by
  have e : E ≤ 28.28 := by linarith only [bending,pi_lt_d4]
  have h2 : 1 ≤ 28.28 * h^2 := cs.trans (mul_le_mul_of_nonneg_right e (sq_nonneg h))
  have sr : 1 ≤ 0.57736 * √3 := by
    have v := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
    nlinarith only [v, Real.sqrt_nonneg 3]
  have cap : h^2 + r^2 ≤ 0.57736 * r := by
    refine moment.trans ((div_le_iff₀ (by positivity : 0 < √3)).mpr ?_)
    linarith only [mul_le_mul_of_nonneg_left sr rp]
  have lower : 0.0695 < r := by
    by_contra! small
    linarith only [h2,cap,sq_nonneg (r-0.0695),small]
  refine ⟨lower, le_of_sq_le_sq ?_ (by positivity)⟩
  linarith only [cap,mul_le_mul_of_nonneg_left lower.le rp,sq_nonneg r]

/-- Completing the square in the pitch. Here F denotes the norm of
the odd right-hand side before multiplication by d^4. -/
theorem eliminate_pitch {r h ho qe qo Eo Ee F b : ℝ} (qe0 : 0 ≤ qe)
    (ratio : h ≤ 2.71*r) (split : r^2 = qe^2 + qo^2)
    (torque : Eo + Ee = b*r^2) (mixed : |Ee| ≤ h*qe)
    (odd : F^2 = ho^2 - 2*b*Eo + b^2*qo^2) :
    F^2 ≤ ho^2 + (2.71*qe)^2 ∧
      F^2 + (b*r)^2 ≤ ho^2 + 2*b*Ee := by
  have aux : F^2 + (b*r)^2 ≤ ho^2 + 2*b*Ee := by
    have e : Eo = b*r^2 - Ee := by linarith only [torque]
    rw [odd,e,mul_pow b r,split]
    nlinarith only [sq_nonneg (b*qe)]
  have u := mixed.trans (mul_le_mul_of_nonneg_right ratio qe0)
  have bb : b*Ee ≤ |b| * (2.71*r*qe) := (le_abs_self (b*Ee)).trans (by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left u (abs_nonneg b))
  have c := sq_nonneg (|b| * r - 2.71*qe)
  rw [sub_sq,mul_pow,sq_abs] at c
  exact ⟨by linarith only [aux,bb,c],aux⟩

structure SupportData where
  energy : ℝ
  d4 : ℝ
  pitch : ℝ
  r : ℝ
  h : ℝ
  ho : ℝ
  qe : ℝ
  qo : ℝ
  oddCross : ℝ
  evenCross : ℝ
  force : ℝ
  m : ℝ
  p : ℝ
  m2 : ℝ
  tail : ℝ
  rp : 0 ≤ r
  qp : 0 ≤ qe
  fp : 0 ≤ force
  mp : 0 ≤ m
  pp : 0 ≤ p
  tp : 0 ≤ tail
  bending : energy ≤ 9*π
  stress : d4 ≤ energy^2/2
  support : 1 ≤ energy*h^2
  moment : h^2+r^2 ≤ r/√3
  split : r^2 = qe^2 + qo^2
  torque : oddCross + evenCross = pitch*r^2
  mixed : |evenCross| ≤ h*qe
  odd : force^2 = ho^2 - 2*pitch*oddCross + pitch^2*qo^2
  triangle : qe^2 + ho^2 ≤ m^2/4
  parseval : m^2 = m2^2 + tail^2
  spectrum : (2*π*m2)^2 + (4*π*tail)^2 ≤ p^2
  closure : 0.563 * |m2| ≤ 0.128 * tail + 0.06 * m

namespace SupportData
variable (S : SupportData)

theorem mode : 2*π*|S.m2| ≤ 0.19*S.p := by
  have tri : S.m ≤ |S.m2| + S.tail := by
    apply le_of_sq_le_sq _ (add_nonneg (abs_nonneg _) S.tp)
    rw [S.parseval,add_sq,sq_abs]
    linarith only [mul_nonneg (abs_nonneg S.m2) S.tp]
  have gap : 4*π*S.tail ≤ S.p :=
    le_of_sq_le_sq ((le_add_of_nonneg_left (sq_nonneg _)).trans S.spectrum) S.pp
  exact projection S.tp tri S.closure gap

theorem m_bound : S.m ≤ 0.0839*S.p :=
  even_angle S.pp S.parseval S.spectrum S.mode

theorem d4_bound : S.d4 ≤ 400 := by
  have ep : 0 < S.energy := pos_of_mul_pos_left (zero_lt_one.trans_le S.support) (sq_nonneg _)
  have e : S.energy ≤ 28.28 := by linarith only [S.bending,pi_lt_d4]
  linarith only [S.stress,pow_le_pow_left₀ ep.le e 2]

/-- The upper estimate (7) for the odd forcing. -/
theorem force_bound : S.d4*S.force ≤ 45.5*S.p := by
  have ratio := (support_ratio S.rp S.bending S.support S.moment).2
  have b := (eliminate_pitch S.qp ratio S.split S.torque S.mixed S.odd).1
  have p := S.mp
  have h : S.force ≤ 2.71*S.m/2 := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [b,S.triangle,sq_nonneg S.ho]
  linarith only [mul_le_mul_of_nonneg_right S.d4_bound S.fp,h,S.m_bound,S.pp]

theorem no_pitch_of_zero (zero : S.p = 0) : S.pitch = 0 := by
  obtain ⟨rp,ratio⟩ := support_ratio S.rp S.bending S.support S.moment
  have m : S.m = 0 := by linarith only [S.mp,S.m_bound,zero]
  have tri := S.triangle
  rw [m] at tri
  have q : S.qe = 0 := by nlinarith only [tri,sq_nonneg S.ho]
  have e : S.evenCross = 0 := by
    have h := S.mixed
    rw [q,mul_zero] at h
    exact abs_nonpos_iff.mp h
  have b := (eliminate_pitch S.qp ratio S.split S.torque S.mixed S.odd).2
  rw [e,mul_zero,add_zero] at b
  have z : S.pitch * S.r = 0 := by nlinarith only [b,tri,sq_nonneg S.qe,sq_nonneg S.force]
  exact (mul_eq_zero.mp z).resolve_right (by linarith only [rp])

end SupportData

/-- Scalar Fourier data for the Euler potential. -/
structure Reference where
  E : ℝ
  lam : ℝ
  cosMode : ℝ
  tail : ℝ
  energy : 28.1099 ≤ E ∧ E ≤ 28.11
  frequency : 0 ≤ lam ∧ lam ≤ 21.56
  mode : cosMode^2 ≤ 1/6
  remainder : 0 ≤ tail ∧ tail ≤ 0.128

namespace Reference
variable (J : Reference)

def v0 : ℝ := 3/2*J.E
def v1 : ℝ := 3*J.lam*J.cosMode
def residual : ℝ := 3*J.lam*J.tail

theorem mean_bounds : 42 ≤ J.v0 ∧ J.v0 ≤ 42.2 := by
  unfold v0
  constructor <;> linarith only [J.energy.1,J.energy.2]

theorem mode_bound : |J.v1| ≤ 26.5 := by
  have cp : |J.cosMode| ≤ 0.409 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [sq_abs]
    linarith only [J.mode]
  rw [v1,abs_mul,abs_of_nonneg (mul_nonneg (by norm_num) J.frequency.1)]
  have lp : 3*J.lam ≤ 3*21.56 := by linarith only [J.frequency.2]
  exact (mul_le_mul lp cp (abs_nonneg _) (by norm_num)).trans (by norm_num)

theorem residual_bound : J.residual ≤ 8.3 :=
  (mul_le_mul (mul_le_mul_of_nonneg_left J.frequency.2 (by norm_num : (0:ℝ) ≤ 3))
    J.remainder.2 J.remainder.1 (by norm_num)).trans (by norm_num)

theorem high_bound : J.v0 + 3*J.lam ≤ 107 := by
  linarith only [J.mean_bounds.2,J.frequency.2]

end Reference

/-- Projections of the normalized derivative into s₁, s₂, and the tail.
The scalar remainder terms use the mean-zero cosine residual and the
projection of 2 cos(2πt) v onto s₃, respectively. -/
structure SplitData (J : Reference) where
  a : ℝ
  c : ℝ
  z : ℝ
  third : ℝ
  D : ℝ
  lowError : ℝ
  crossError : ℝ
  high : ℝ
  norm : a^2+c^2+z^2 = 1
  zp : 0 ≤ z
  thirdBound : |third| ≤ z
  spectrum : (2*π)^2*a^2 + (4*π)^2*c^2 + (6*π)^2*z^2 ≤ D
  lowCS : lowError ≤ J.residual * √((a^2+c^2)^2/2 + 3*a^2*c^2)
  crossCS : crossError ≤ J.residual * (√2 * (|a| + |c|)) * z
  tailCS : high ≤ (J.v0 + 3*J.lam)*z^2

namespace SplitData
variable {J : Reference} (T : SplitData J)

def low : ℝ := J.v0*(T.a^2+T.c^2) + 2*J.v1*T.a*T.c + T.lowError
def cross : ℝ := J.v1*T.c*T.third + T.crossError
def referenceForm : ℝ := T.low + 2*T.cross + T.high

private theorem c_bound : |T.c| ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [sq_abs]
  linarith only [T.norm,sq_nonneg T.a,sq_nonneg T.z]

theorem kinetic (small : |T.a| ≤ 0.19) : 153.5 + 197*T.z^2 ≤ T.D := by
  have a2 := pow_le_pow_left₀ (abs_nonneg _) small 2
  rw [sq_abs] at a2
  have lo : 153.5 + 197*T.z^2 ≤ 3.1415^2 * (4*T.a^2+16*T.c^2+36*T.z^2) := by
    linarith only [T.norm,a2,sq_nonneg T.z]
  have pi2 := pow_le_pow_left₀ (by norm_num) pi_gt_d4.le 2
  refine lo.trans ((mul_le_mul_of_nonneg_right pi2 (by positivity)).trans ?_)
  exact le_trans (le_of_eq (by ring)) T.spectrum

private theorem low_bound (small : |T.a| ≤ 0.19) : T.low ≤ 60 - 42*T.z^2 := by
  have a2 := pow_le_pow_left₀ (abs_nonneg _) small 2
  rw [sq_abs] at a2
  have ss : T.a^2 + T.c^2 ≤ 1 := by linarith only [T.norm,sq_nonneg T.z]
  have c2 : T.c^2 ≤ 1 := by linarith only [ss,sq_nonneg T.a]
  have b : √((T.a^2+T.c^2)^2/2 + 3*T.a^2*T.c^2) ≤ 0.78 := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by norm_num,?_⟩
    have m := mul_le_mul a2 c2 (sq_nonneg _) (by norm_num)
    linarith only [pow_le_pow_left₀ (by positivity) ss 2,m]
  have e := T.lowCS.trans (mul_le_mul J.residual_bound b (Real.sqrt_nonneg _) (by norm_num))
  have mean := mul_le_mul_of_nonneg_left J.mean_bounds.1 (sq_nonneg T.z)
  have mixed : 2*J.v1*T.a*T.c ≤ 2*26.5*0.19*1 := by
    apply (le_abs_self _).trans
    simp only [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul
      (mul_le_mul (mul_le_mul_of_nonneg_left J.mode_bound (by norm_num)) small
        (abs_nonneg _) (by norm_num)) T.c_bound (abs_nonneg _) (by norm_num)
  unfold low
  linarith only [mean,J.mean_bounds.2,e,mixed,congrArg (J.v0 * ·) T.norm]

private theorem cross_bound (small : |T.a| ≤ 0.19) : T.cross ≤ 41*T.z := by
  have s : √2 ≤ 1.415 := (Real.sqrt_le_iff).mpr ⟨by norm_num,by norm_num⟩
  have v := mul_le_mul s (add_le_add small T.c_bound)
    (add_nonneg (abs_nonneg _) (abs_nonneg _)) (by norm_num)
  have e := T.crossCS.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul J.residual_bound v (by positivity) (by norm_num)) T.zp)
  have b : J.v1*T.c*T.third ≤ 26.5*1*T.z := by
    apply (le_abs_self _).trans
    rw [abs_mul,abs_mul]
    exact mul_le_mul (mul_le_mul J.mode_bound T.c_bound (abs_nonneg _) (by norm_num))
      T.thirdBound (abs_nonneg _) (by norm_num)
  unfold cross
  linarith only [b,e,T.zp]

/-- Estimate (8) on the Euler reference potential. -/
theorem potential (small : |T.a| ≤ 0.19) : T.referenceForm ≤ 60+82*T.z+65*T.z^2 := by
  have tail := T.tailCS.trans (mul_le_mul_of_nonneg_right J.high_bound (sq_nonneg _))
  unfold referenceForm
  linarith only [T.low_bound small,T.cross_bound small,tail]

end SplitData

theorem young_potential (k w p : ℝ) :
    3/2*k^2 + p^2/2 ≤ 1.18*(3/2*w^2) +
      3/2*(1+1/0.18)*((k-w)^2+p^2) := by
  linarith only [sq_nonneg (k-1.18*w),sq_nonneg p]

private theorem final_quadratic (z : ℝ) :
    46 < (1-1.2/26)*(153.5+197*z^2) - 1.2*169/26 - 1.18*(60+82*z+65*z^2) := by
  linarith only [sq_nonneg (z-0.44),sq_nonneg z]

/-- Estimate (9) after integration of the pointwise Young inequality. -/
theorem energy_gap {J : Reference} (T : SplitData J) (small : |T.a| ≤ 0.19)
    {V dev supSq : ℝ} (dev0 : 0 ≤ dev) (closeness : dev ≤ 0.493^2)
    (supremum : supSq ≤ √T.D / 2)
    (young : V ≤ 1.18*T.referenceForm + 3/2*(1+1/0.18)*dev*supSq) :
    46 < T.D - V := by
  have d := T.kinetic small
  have dp : 0 ≤ T.D := by linarith only [d,sq_nonneg T.z]
  have cap : √T.D ≤ (T.D + 169)/26 := by
    linarith only [Real.sq_sqrt dp,sq_nonneg (√T.D-13)]
  have t := mul_le_mul_of_nonneg_left supremum dev0
  have w := mul_le_mul_of_nonneg_right closeness (by positivity : 0 ≤ √T.D/2)
  have u : V ≤ 1.18*(60+82*T.z+65*T.z^2) + 1.2*√T.D := by
    linarith only [young,t,w,T.potential small,Real.sqrt_nonneg T.D]
  linarith only [u,cap,d,final_quadratic T.z]

/-- If the normalized odd test is available whenever p is nonzero, the
upper and lower energy inequalities force p to vanish and eliminate pitch. -/
theorem no_rotation (S : SupportData) (J : Reference)
    (test : 0 < S.p → ∃ T : SplitData J, ∃ V dev supSq : ℝ,
      |T.a| * S.p = 2*π*|S.m2| ∧ 0 ≤ dev ∧ dev ≤ 0.493^2 ∧ supSq ≤ √T.D / 2 ∧
      V ≤ 1.18*T.referenceForm + 3/2*(1+1/0.18)*dev*supSq ∧
      (T.D-V)*S.p ≤ S.d4*S.force) :
    S.p = 0 ∧ S.pitch = 0 := by
  have z : S.p = 0 := by
    by_contra hn
    have hp := lt_of_le_of_ne S.pp (Ne.symm hn)
    obtain ⟨T,V,dev,supSq,proj,dev0,close,sup,young,eqn⟩ := test hp
    have low := energy_gap T ((mul_le_mul_iff_left₀ hp).mp (proj.le.trans S.mode))
      dev0 close sup young
    linarith only [mul_lt_mul_of_pos_right low hp,eqn,S.force_bound,hp]
  exact ⟨z,S.no_pitch_of_zero z⟩

end ClosedSimilarity.BernAdj.RotationEnergy
#print axioms ClosedSimilarity.BernAdj.RotationEnergy.no_rotation
