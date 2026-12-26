import SolitonClassification.Excess.SecantExpansion

/-! # The logarithmic term in the paired integral with an explicit uniform remainder -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Excess

section

variable {e s t x y b a κ δ M R X ε : ℝ} {p : Profile} {z : Motion}

variable {d : Dial}

variable {B K C u v : ℝ}

variable {r w j H T : ℝ}

/-- The normalized antiderivative of the secant, on [0,π/2). -/
def logSec (x : ℝ) := log (1+sin x)-log (cos x)

@[simp] theorem logSec_zero : logSec 0=0 := by simp [logSec]

theorem logSec_rate (i : 0≤x) (j : x<π/2) :
    HasDerivAt logSec (1/cos x) x := by
  have a := cos_plus i j
  have b := quarter_sin i j
  have c : 0<1+sin x := by linarith only [b]
  apply ((((Real.hasDerivAt_sin x).const_add 1).log c.ne').sub
    ((Real.hasDerivAt_cos x).log a.ne')).congr_deriv
  field_simp
  linarith only [sin_sq_add_cos_sq x]

def sweep (Z : ℂ) (b x : ℝ) :=
  sin x+Z.re*(cos x-1)+(Z.im+π*b/4)^2/2*logSec x

@[simp] theorem sweep_zero (Z : ℂ) (b : ℝ) : sweep Z b 0=0 := by simp [sweep]

theorem sweep_rate (Z : ℂ) (b : ℝ) (i : 0≤x) (j : x<π/2) :
    HasDerivAt (sweep Z b) (secant Z b x) x := by
  apply (((Real.hasDerivAt_sin x).add (((Real.hasDerivAt_cos x).sub_const 1).const_mul
    Z.re)).add ((logSec_rate i j).const_mul ((Z.im+π*b/4)^2/2))).congr_deriv
  rw [secant]
  have a := cos_plus i j
  field_simp
  ring

end

/-! ## Integrate the speed before the cut, uniformly in the upper limit -/

section

variable {e s t x y b a κ δ M R X ε : ℝ} {p : Profile} {z : Motion}

variable {d : Dial}

variable {B K C u v : ℝ}

namespace Narrow
variable (f : Narrow p C)
include f

theorem integrate_arc (i : e^2=1) (j : x ∈ Icc 0 (stopAngle p C)) :
    let d := f.side i
    |omega0*d.time x-sweep (d.U 0) p.b x| ≤ 11000*C^3*mesh p^2 := by
  let d := f.side i
  have u := mesh_pos p
  have h := f.cp
  have z : ‖omega0*d.time 0-sweep (d.U 0) p.b 0‖≤0 := by simp
  have a : ‖omega0*d.time x-sweep (d.U 0) p.b x‖≤
      0+1000*C^3*mesh p^2*x+9000*C^3*mesh p^3/cos x^1 := by
    refine integrate_secant (f:=fun x => omega0*d.time x-sweep (d.U 0) p.b x)
      (Or.inl rfl) f.angle_lt (by positivity) z ?_ j
    intro s y
    refine ⟨_,((Dial.dtime ((f.central i).active s y)).const_mul omega0).sub
      (sweep_rate _ _ y.1 (y.2.trans_lt f.angle_lt)),?_⟩
    rw [Real.norm_eq_abs,mul_div_cancel₀ _ omega0_pos.ne']
    exact f.arc_error i y
  rw [Real.norm_eq_abs,pow_one] at a
  linarith only [a,cube_over u (by positivity : 0≤9000*C^3) (f.cosine j),
    mul_le_mul_of_nonneg_left (quarter_bound (j.2.trans_lt f.angle_lt))
      (by positivity : 0≤C^3*mesh p^2)]

end Narrow

end

/-! ## The opposite real parts cancel in the sum of the two sweeps -/

section

variable {e s t x y b a κ δ M R X ε : ℝ} {p : Profile} {z : Motion}

variable {d : Dial}

variable {B K C u v : ℝ}

def transverse (p : Profile) := (initial p).im^2+(π*p.b/4)^2

theorem transverse_scale (p : Profile) : magnitude p*mesh p^2=transverse p := by
  have h := raise_pos p
  unfold magnitude mesh pitch offset transverse
  field_simp
  ring

theorem sweep_pair (Z : ℂ) (b x : ℝ) :
    sweep Z b x+sweep (-Z) b x=2*sin x+(Z.im^2+(π*b/4)^2)*logSec x := by
  simp only [sweep,Complex.neg_re,Complex.neg_im]
  ring

theorem log_at_cut (f : Stage p C) :
    |logSec (stopAngle p C)-2/3*log p.A|≤30*C := by
  have w := f.cp
  have v := mesh_pos p
  have e : log (mesh p)= -(2/3*log p.A) := by
    rw [mesh,Real.log_inv,raise,Real.log_rpow p.Ap]
  rw [logSec,f.stop_cos,Real.log_mul (by positivity) v.ne',e]
  have a := quarter_sin f.angle_pos.le f.angle_lt
  have b := sin_le_one (stopAngle p C)
  have k := Real.log_nonneg (show 1≤1+sin (stopAngle p C) by linarith only [a])
  have l := Real.log_le_sub_one_of_pos (show 0<1+sin (stopAngle p C) by linarith only [a])
  have s := Real.log_nonneg (show 1≤30*C by linarith only [f.large])
  have t := Real.log_le_self (by positivity : 0≤30*C)
  exact abs_le.mpr ⟨by linarith only [k,t],by linarith only [l,s,b,f.large]⟩

theorem transverse_bound (f : Narrow p C) : transverse p≤2*(C*mesh p)^2 := by
  have h := pow_le_pow_left₀ (abs_nonneg _) f.height 2
  rw [sq_abs] at h
  have a : |π*p.b/4|≤C*mesh p := by
    rw [abs_div,abs_mul,abs_of_pos pi_pos,abs_of_pos (by norm_num : (0:ℝ)<4)]
    linarith only [f.speed,mul_le_mul_of_nonneg_right Real.pi_lt_four.le (abs_nonneg p.b)]
  have k := pow_le_pow_left₀ (abs_nonneg _) a 2
  rw [sq_abs] at k
  unfold transverse
  linarith only [k,h]

open Classical in
def duration (p : Profile) (C : ℝ) (i : e^2=1) :=
  if h : Stage p C then (h.side i).time (stopAngle p C) else 0

def leftTime (p : Profile) (C : ℝ) := duration p C (e:= -1) (by norm_num)
def rightTime (p : Profile) (C : ℝ) := duration p C (e:=1) (by norm_num)
def spanTime (p : Profile) (C : ℝ) := rightTime p C+leftTime p C

theorem Stage.duration_eq (f : Stage p C) (i : e^2=1) :
    duration p C i=(f.side i).time (stopAngle p C) := by rw [duration,dif_pos f]

end

/-! ## The logarithmic correction with a uniform quadratic remainder -/

section

variable {e s t x y b a κ δ M R X ε : ℝ} {p : Profile} {z : Motion}

variable {d : Dial}

variable {B K C u v : ℝ}

namespace Narrow
variable (f : Narrow p C)
include f

theorem paired :
    |omega0*spanTime p C-(2*sin (stopAngle p C)+transverse p*logSec (stopAngle p C))| ≤
      22000*C^3*mesh p^2 := by
  have h (e) (i : e^2=1) := f.integrate_arc i (right_mem_Icc.mpr f.angle_pos.le)
  have a := h 1 (by norm_num)
  have b := h (-1) (by norm_num)
  dsimp only at a b
  rw [f.start,Complex.ofReal_one,one_mul] at a
  rw [f.start,Complex.ofReal_neg,Complex.ofReal_one,neg_mul,one_mul] at b
  rw [spanTime,leftTime,rightTime,f.duration_eq,f.duration_eq,transverse,
    ←sweep_pair,mul_add,add_sub_add_comm]
  exact (abs_add_le _ _).trans ((add_le_add a b).trans_eq (by ring))

theorem cut_log_error :
    |transverse p*logSec (stopAngle p C)-2/3*magnitude p*(mesh p^2*log p.A)| ≤
      60*C^3*mesh p^2 := by
  have h := f.cp
  have g : 0≤transverse p := by unfold transverse;positivity
  rw [show 2/3*magnitude p*(mesh p^2*log p.A)=transverse p*(2/3*log p.A) by
        rw [←transverse_scale];ring,←mul_sub,abs_mul,abs_of_nonneg g]
  exact (mul_le_mul (transverse_bound f) (log_at_cut f.toStage) (abs_nonneg _)
    (by positivity)).trans_eq (by ring)

theorem cut_sin_error : |2*sin (stopAngle p C)-2|≤1800*C^3*mesh p^2 := by
  have k := sin_gap f.angle_pos.le f.angle_lt
  rw [f.stop_cos] at k
  have e := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ f.large (by decide : 2≤3))
    (sq_nonneg (mesh p))
  rw [abs_of_nonpos (by linarith only [Real.sin_le_one (stopAngle p C)] :
    2*sin (stopAngle p C)-2≤0)]
  linarith only [k,e]

/-- No integration error has logarithmic size. -/
theorem span :
    |omega0*spanTime p C-2-2/3*magnitude p*(mesh p^2*log p.A)| ≤
      24000*C^3*mesh p^2 := by
  have h := f.cp
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp f.paired).1,(abs_le.mp f.cut_log_error).1,
    (abs_le.mp f.cut_sin_error).1,show 0≤C^3*mesh p^2 by positivity],
    by linarith only [(abs_le.mp f.paired).2,(abs_le.mp f.cut_log_error).2,
      (abs_le.mp f.cut_sin_error).2,show 0≤C^3*mesh p^2 by positivity]⟩

end Narrow

end

end Excess

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Excess.sweep_rate
#print axioms ClosedSimilarity.Limits.Excess.Narrow.integrate_arc
#print axioms ClosedSimilarity.Limits.Excess.log_at_cut
#print axioms ClosedSimilarity.Limits.Excess.transverse_bound
#print axioms ClosedSimilarity.Limits.Excess.sweep_pair
#print axioms ClosedSimilarity.Limits.Excess.Narrow.span
