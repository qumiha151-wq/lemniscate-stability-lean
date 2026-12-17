import Migration.Density.Source
import Migration.Density.Peaks

/-! Estimating the shift and the current at all frequencies. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Density
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

section

namespace Phase
open Real Transport
variable (o : Phase)

def center : ℂ := 2+(o.d:ℂ)^2*(o.om+2)

theorem center_eq : o.center*o.A = -2*(o.R 0+o.d*o.z 0) := by
  have e : o.b 0 = o.a := by simp [o.trace 0,si]
  simp only [center,R,wm,si,co,Real.sin_zero,Real.cos_zero,
    Complex.ofReal_zero,Complex.ofReal_one,e]
  linear_combination (o.d:ℂ)^2*o.shift

variable {o} {μ N : ℝ}

theorem Data.majorant (s : o.Data μ N) :
    1+(μ*o.d)^2 ≤ 2*‖o.center‖ := by
  have a := Complex.re_le_norm o.center
  have b := Complex.abs_im_le_norm o.center
  simp only [center,←Complex.ofReal_pow,Complex.add_re,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,Complex.re_ofNat,zero_mul,sub_zero,s.hz] at a
  simp only [center,←Complex.ofReal_pow,Complex.add_im,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.im_ofNat,zero_mul,add_zero,zero_add] at b
  rw [abs_mul,abs_of_nonneg (sq_nonneg o.d)] at b
  rw [mul_pow,s.m,center,←Complex.ofReal_pow]
  linarith [sq_nonneg o.d]

theorem Data.center_est (s : o.Data μ N) :
    (1+(μ*o.d)^2)*(μ*‖o.A‖) ≤
      4*(μ*o.d*‖o.z 0‖+72*N*(1+μ*o.d)) := by
  have c := congrArg norm o.center_eq
  rw [norm_mul,norm_mul,norm_neg,Complex.norm_two] at c
  have e := norm_add_le (o.R 0) ((o.d:ℂ)*o.z 0)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos o.pos] at e
  have t := (s.transport 0).1
  simp only [rad,sin_zero,abs_zero,zero_add] at t
  have pm := s.pm
  refine (mul_le_mul_of_nonneg_right s.majorant
    (by positivity : 0≤μ*‖o.A‖)).trans ?_
  linarith [mul_le_mul_of_nonneg_left e pm.le, congrArg (fun r => μ*r) c]

end Phase

end

section

namespace Phase
open Real Transport

theorem Data.one {o : Phase} {μ N : ℝ} (s : o.Data μ N) : 1≤μ := by
  nlinarith [s.pm,s.m,abs_nonneg o.om.im]

/-- H can be chosen as N plus the height norm times min(1, μd).
Keeping the smaller factor is essential for absorption. -/
structure Major (o : Phase) (μ N H : ℝ) : Prop extends Data o μ N where
  nh : N≤H
  small_height : ∀ x, μ*o.d*(μ*‖o.y x‖+‖o.z x‖) ≤ (1+μ*o.d)*H

variable {o : Phase} {μ N H : ℝ}

theorem Major.ph (s : o.Major μ N H) : 0≤H := s.pn.trans s.nh

theorem Major.A (s : o.Major μ N H) : (1+μ*o.d)*(μ*‖o.A‖) ≤ 584*H := by
  have m := s.pm
  have p := o.pos
  have h := s.ph
  have b : μ*o.d*‖o.z 0‖ ≤ (1+μ*o.d)*H := by
    linarith [s.small_height 0,show 0≤μ*o.d*(μ*‖o.y 0‖) by positivity]
  have e : (1+(μ*o.d)^2)*(μ*‖o.A‖) ≤ 292*(1+μ*o.d)*H := by
    linarith [s.toData.center_est,mul_le_mul_of_nonneg_right s.nh
      (show 0≤1+μ*o.d by positivity)]
  have t : (1+μ*o.d)^2 ≤ 2*(1+(μ*o.d)^2) := by nlinarith [sq_nonneg (1-μ*o.d)]
  apply le_of_mul_le_mul_left _ (show 0<1+(μ*o.d)^2 by positivity)
  linarith [mul_le_mul_of_nonneg_left e (show 0≤1+μ*o.d by positivity),
    mul_le_mul_of_nonneg_right t h]

theorem Major.shift_bound (s : o.Major μ N H) :
    (1/μ+o.d)*‖o.a‖ ≤ 1460*H := by
  have m := s.pm
  have p := o.pos
  have e : ‖o.om+4‖ ≤ 5*μ^2 := by
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_ofNat]
    nlinarith [Root.norm s.hz s.m,s.toData.one]
  have a := congrArg norm o.shift
  rw [norm_mul,norm_mul,Complex.norm_two] at a
  have b : 2*‖o.a‖≤5*μ^2*‖o.A‖ := by rw [←a]; exact mul_le_mul_of_nonneg_right e (norm_nonneg _)
  apply le_of_mul_le_mul_left _ m
  rw [←mul_assoc,mul_add μ (1/μ),mul_div_cancel₀ _ m.ne']
  linarith [mul_le_mul_of_nonneg_left b (show 0≤1+μ*o.d by positivity),
    mul_le_mul_of_nonneg_left s.A m.le]

end Phase

end

section

namespace Phase
open Real Transport

theorem norm_si (x : ℝ) : ‖si x‖=|sin x| := by rw [si,Complex.norm_real,Real.norm_eq_abs]
theorem norm_co (x : ℝ) : ‖co x‖≤1 := by rw [co,Complex.norm_real,Real.norm_eq_abs];exact abs_cos_le_one _
theorem norm_k (o : Phase) : ‖1-(o.d:ℂ)^2‖≤1 := by
  rw [←Complex.ofReal_pow,←Complex.ofReal_one,←Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,abs_le]
  constructor <;> nlinarith [o.pos,o.small]

variable {o : Phase} {μ N H : ℝ}

theorem Major.first (s : o.Major μ N H) (x : ℝ) :
    ‖o.om*((o.d:ℂ)*co x*o.y x)‖ ≤ (1+μ*o.d)*H := by
  have pm := s.pm
  have pd := o.pos
  rw [norm_mul,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pd]
  refine (mul_le_mul_of_nonneg_right (Root.norm s.hz s.m) (by positivity)).trans ?_
  linarith [mul_le_mul_of_nonneg_left (norm_co x)
    (show 0≤μ^2*o.d*‖o.y x‖ by positivity),s.small_height x,
    show 0≤μ*o.d*‖o.z x‖ by positivity]

theorem Major.harmonic (s : o.Major μ N H) (x : ℝ) :
    ‖o.om*((1-(o.d:ℂ)^2)*si x*co x*o.A)‖ ≤ 584*μ*|sin x| *H := by
  have pm := s.pm
  have pd := o.pos
  have c : ‖(1-(o.d:ℂ)^2)*si x*co x*o.A‖ ≤ |sin x| *‖o.A‖ := by
    rw [norm_mul,norm_mul,norm_mul,norm_si]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact (mul_le_of_le_one_right (by positivity) (norm_co x)).trans
      (mul_le_of_le_one_left (abs_nonneg _) (norm_k o))
  rw [norm_mul]
  refine (mul_le_mul (Root.norm s.hz s.m) c (norm_nonneg _) (sq_nonneg _)).trans ?_
  linarith [mul_le_mul_of_nonneg_left s.A (show 0≤μ*|sin x| by positivity),
    show 0≤μ^3*o.d*‖o.A‖*|sin x| by positivity]

theorem Major.current (s : o.Major μ N H) (x : ℝ) :
    ‖o.I x‖ ≤ 656*H*rad μ o.d x := by
  have id : o.I x=o.om*((o.d:ℂ)*co x*o.y x)-o.om*((1-(o.d:ℂ)^2)*si x*co x*o.A)
      -o.om*o.p x := by
    unfold p
    rw [mul_sub o.om (_-_),mul_sub o.om _ (o.I x/o.om),mul_div_cancel₀ _ o.freq]
    ring
  rw [id]
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add_left (norm_sub_le _ _) _).trans ?_
  have b := (s.toData.transport x).2.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left s.nh (by norm_num : (0:ℝ)≤72))
      (rad_pos s.pm o.pos.le x).le)
  have e := s.ph
  have p := s.pm
  have h := o.pos
  unfold rad at b ⊢
  linarith [s.first x,s.harmonic x,show 0≤μ*o.d*H by positivity]

theorem Major.sum (s : o.Major μ N H) (x : ℝ) :
    ‖o.I x+o.J x‖ ≤ 657*H*rad μ o.d x := by
  refine (norm_add_le _ _).trans ?_
  linarith [s.current x, s.J x,
    mul_le_mul_of_nonneg_right s.nh (rad_pos s.pm o.pos.le x).le]

end Phase

end

end MigrationGeometry.Density
