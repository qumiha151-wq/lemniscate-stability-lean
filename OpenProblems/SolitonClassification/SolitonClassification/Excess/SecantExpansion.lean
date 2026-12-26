import SolitonClassification.Excess.PeakCuts

/-! # A direct difference of squares isolates the secant in the time derivative -/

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

/-- A square difference, with no square-root Taylor expansion. -/
theorem square_error (i : |j|≤r) (l : |w|≤r) (k : |j+w|≤r*x) :
    |j^2-w^2|≤2*r^2*x := by
  have a := (abs_sub j w).trans (add_le_add i l)
  have p := (abs_nonneg _).trans i
  rw [sq_sub_sq,abs_mul]
  exact (mul_le_mul k a (abs_nonneg _) ((abs_nonneg _).trans k)).trans_eq (by ring)

theorem secant_error (u : 0<x) (v : 0≤r) (i : x≤T) (g : |T-2*x|≤r)
    (l : |w|≤r) (k : |H*T-w^2|≤2*r^2*x) :
    |H-w^2/(2*x)|≤2*r^2+r^3/x^2 := by
  have t := u.trans_le i
  have z : w^2≤r^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) l 2
  have h : |w^2/(2*x)*(T-2*x)|≤r^3/x := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0≤w^2/(2*x))]
    refine (mul_le_mul (div_le_div_of_nonneg_right z (by positivity : 0≤2*x)) g
      (abs_nonneg _) (by positivity)).trans ?_
    rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) u]
    linarith only [show 0≤r^3*x by positivity]
  have m := abs_sub (H*T-w^2) (w^2/(2*x)*(T-2*x))
  have d : (H-w^2/(2*x))*T=(H*T-w^2)-w^2/(2*x)*(T-2*x) := by field_simp;ring
  rw [←mul_le_mul_iff_left₀ t,←abs_of_pos t,←abs_mul,abs_of_pos t,d]
  refine (m.trans (add_le_add k h)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left i (by positivity))
  apply le_of_eq
  field_simp

theorem complex_secant {z : ℂ} (u : 0<x) (s : r≤x)
    (a : ‖z-(x:ℂ)‖≤r/2) (b : |w|≤r) (c : |z.im+w|≤r*x) :
    |‖z‖-z.re-w^2/(2*x)|≤2*r^2+r^3/x^2 := by
  have v := (abs_nonneg _).trans b
  have f := (Complex.abs_re_le_norm _).trans a
  have k := (Complex.abs_im_le_norm _).trans a
  have h := (abs_norm_sub_norm_le _ _).trans a
  rw [Complex.sub_re,Complex.ofReal_re] at f
  rw [Complex.sub_im,Complex.ofReal_im,sub_zero] at k
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos u] at h
  have r₁ : |‖z‖+z.re-2*x|≤r := by
    rw [show ‖z‖+z.re-2*x=(‖z‖-x)+(z.re-x) by ring]
    exact (abs_add_le _ _).trans ((add_le_add h f).trans_eq (by ring))
  have l : x≤‖z‖+z.re := by linarith only [(abs_le.mp r₁).1,s]
  refine secant_error u v l r₁ b ?_
  rw [mul_comm (‖z‖-z.re),←sq_sub_sq,←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  rw [show z.re*z.re+z.im*z.im-z.re^2=z.im^2 by ring]
  exact square_error (k.trans (by linarith only [v])) b c

end

/-! ## Freeze the transverse velocity at the missing quarter turn -/

section

variable {e s t x y b a κ δ M R X ε : ℝ} {p : Profile} {z : Motion}

variable {d : Dial}

variable {B K C u v : ℝ}

variable {r w j H T : ℝ}

theorem remaining_angle (a : 0≤x) (b : x<π/2) : π/2-x≤2*cos x := by
  have g := half_sin (sub_nonneg.mpr b.le) (show π/2-x≤π/2 by linarith only [a])
  rw [Real.sin_pi_div_two_sub] at g
  linarith only [g]

theorem final_weight {Z : ℂ} (m : ‖Z‖≤8*R) (l : |b|≤R) :
    |Z.im+π*b/4|≤9*R := by
  have e := (Complex.abs_im_le_norm _).trans m
  refine (abs_add_le _ _).trans ?_
  rw [abs_div,abs_mul,abs_of_pos pi_pos,abs_of_pos (by norm_num : (0:ℝ)<4)]
  linarith only [e,l,mul_le_mul_of_nonneg_right Real.pi_lt_four.le (abs_nonneg b)]

theorem endpoint_weight {Z : ℂ} (m : ‖Z‖≤8*R) (l : |b|≤R) (i : 0≤x) (j : x<π/2) :
    |(vel1 Z b x).im+(Z.im+π*b/4)|≤20*R*cos x := by
  have t := cos_plus i j
  have e := (abs_nonneg _).trans l
  have h : |1-sin x|≤cos x := by
    rw [abs_of_nonneg (sub_nonneg.mpr (sin_le_one _))]
    exact sin_gap_linear i j
  have u : |π/2-x|≤2*cos x := by
    rw [abs_of_pos (sub_pos.mpr j)]
    exact remaining_angle i j
  have k := mul_le_mul (final_weight m l) h (abs_nonneg _) (by positivity)
  have g := mul_le_mul (mul_le_mul l u (abs_nonneg _) e) (abs_sin_le_one x)
    (abs_nonneg _) (by positivity)
  rw [vel1_im,show -(Z.im+b*x/2)*sin x+(Z.im+π*b/4)=
    (Z.im+π*b/4)*(1-sin x)+b*(π/2-x)*sin x/2 by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div,abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [k,g,mul_nonneg e t.le]

theorem near_cosine {Z : ℂ} (m : ‖Z‖≤8*R) (l : |b|≤R) (i : 0≤x) (j : x<π/2) :
    ‖vel1 Z b x-(cos x:ℂ)‖≤10*R := by
  have e := (abs_nonneg _).trans l
  rw [vel1,sub_right_comm]
  apply (norm_sub_le _ _).trans
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one,
    abs_mul,abs_mul,abs_div,abs_of_nonneg i,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have k := mul_le_mul (div_le_div_of_nonneg_right l (by norm_num : (0:ℝ)≤2))
    (quarter_bound j) i (by positivity)
  have g := mul_le_mul k (abs_sin_le_one x) (abs_nonneg _) (by positivity)
  linarith only [g,(vel0_near Z x).trans m,e]

end

/-! ## A pointwise formula for the speed in slow time -/

section

variable {e s t x y b a κ δ M R X ε : ℝ} {p : Profile} {z : Motion}

variable {d : Dial}

variable {B K C u v : ℝ}

variable {r w j H T : ℝ}

def secant (Z : ℂ) (b x : ℝ) :=
  cos x-Z.re*sin x+(Z.im+π*b/4)^2/(2*cos x)

theorem velocity_secant {Z : ℂ} (m : ‖Z‖≤8*R) (l : |b|≤R) (i : 0≤x) (j : x<π/2)
    (k : 20*R≤cos x) :
    |‖vel1 Z b x‖-secant Z b x|≤2*(20*R)^2+(20*R)^3/cos x^2 := by
  have e := (abs_nonneg _).trans l
  have a := complex_secant (cos_plus i j) k
    ((near_cosine m l i j).trans (by linarith))
    ((final_weight m l).trans (by linarith only [e])) (endpoint_weight m l i j)
  rw [secant,←vel1_re,←sub_sub]
  exact a

namespace Narrow
variable (f : Narrow p C)
include f

theorem arc_error (i : e^2=1) (j : x ∈ Icc 0 (stopAngle p C)) :
    let d := f.side i
    |d.r x-secant (d.U 0) p.b x|≤
      1000*C^3*mesh p^2+9000*C^3*mesh p^3/cos x^2 := by
  have h := f.cp
  have u := mesh_pos p
  have w : C≤C^3 := by simpa only [pow_one] using pow_le_pow_right₀ f.large (by decide : 1≤3)
  have y : 20*(C*mesh p)≤cos x := by
    linarith only [f.room j,mul_nonneg h.le u.le]
  have v := velocity_secant (R:=C*mesh p) (Z:=(f.side i).U 0)
    (by simpa only [mul_assoc] using f.initial_norm i)
    f.speed j.1 (j.2.trans_lt f.angle_lt) y
  have k := (abs_norm_sub_norm_le _ _).trans (f.refined i j).1
  rw [Dial.V_norm] at k
  refine (abs_sub_le _ _ _).trans ((add_le_add k v).trans ?_)
  have s := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ f.large (by decide : 2≤3))
    (sq_nonneg (mesh p))
  have t := mul_le_mul_of_nonneg_right w (by positivity : 0≤mesh p^3/cos x^2)
  simp only [div_eq_mul_inv] at t ⊢
  linarith only [s,t,show 0≤C^3*mesh p^2 by positivity,
    show 0≤C^3*mesh p^3*(cos x^2)⁻¹ by positivity]

end Narrow

end

end Excess

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Excess.complex_secant
#print axioms ClosedSimilarity.Limits.Excess.endpoint_weight
#print axioms ClosedSimilarity.Limits.Excess.near_cosine
#print axioms ClosedSimilarity.Limits.Excess.Narrow.arc_error
