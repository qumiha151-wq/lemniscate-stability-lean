import Migration.Density.Lap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Migration.Density.Center

/-! Control of the singular quotient, with a continuous value at every turn. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Density
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

section

namespace Fold

open Real

theorem nearest (x : ℝ) : ∃ a : ℝ, sin a = 0 ∧ |x-a|≤2*|sin x| ∧
    ∀ t : ℝ, |sin t|≤|t-a| := by
  obtain ⟨k,h⟩ := Circle.reduce pi_pos (x+π/2)
  rw [zsmul_eq_mul] at h
  let a := (k:ℝ)*π
  have zero : sin a = 0 := sin_int_mul_pi k
  have e (t : ℝ) : |sin (t-a)|=|sin t| := by
    rw [sin_sub,zero,mul_zero,sub_zero,abs_mul,abs_cos_int_mul_pi k,mul_one]
  have d : |x-a|≤π/2 := by
    unfold a
    rw [abs_le]
    constructor <;> linarith [h.1,h.2]
  have b := mul_abs_le_abs_sin d
  rw [e,div_mul_eq_mul_div,div_le_iff₀ pi_pos] at b
  refine ⟨a,zero,?_,fun t => ?_⟩
  · linarith [mul_le_mul_of_nonneg_left pi_lt_four.le (abs_nonneg (sin x))]
  · rw [←e t]
    exact abs_sin_le_abs

theorem transport {f g : ℝ → ℂ} {s t D : ℝ} (_h : 0≤D)
    (d : ∀ x, HasDerivAt f (g x) x)
    (bound : ∀ x, |x-s|≤|t-s| → ‖g x‖≤D) :
    ‖f t-f s‖≤D*|t-s| := by
  let a := |t-s|
  have p : 0≤a := abs_nonneg _
  have b (x : ℝ) (hx : x ∈ Icc (s-a) (s+a)) : ‖g x‖≤D :=
    bound x (abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩)
  have q : t ∈ Icc (s-a) (s+a) := by
    constructor <;> unfold a <;> linarith [le_abs_self (t-s),neg_le_abs (t-s)]
  have e := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f:=f) (f':=g) (fun x _ => (d x).hasDerivWithinAt) b
    (convex_Icc (s-a) (s+a)) (show s∈Icc (s-a) (s+a) by constructor <;> linarith) q
  simpa only [Real.norm_eq_abs] using e
end Fold

end

section

namespace Phase
open Real Transport

def radius (o : Phase) (x : ℝ) := |sin x|+o.d

theorem rad_eq (o : Phase) (μ x : ℝ) : rad μ o.d x = 1+μ*o.radius x := rfl

theorem radius_pos (o : Phase) (x : ℝ) : 0<o.radius x :=
  add_pos_of_nonneg_of_pos (abs_nonneg _) o.pos

theorem radius_term (o : Phase) (x : ℝ) : o.d ≤ o.radius x :=
  le_add_of_nonneg_left (abs_nonneg _)

theorem mass_lower (o : Phase) (x : ℝ) : o.radius x^2 ≤ 4*mass o.d x := by
  have h : 1/2 ≤ 1-o.d^2 := by nlinarith [o.pos,o.small]
  unfold radius mass
  nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg (sin x)),
    sq_nonneg (|sin x|-o.d),sq_abs (sin x),sq_nonneg o.d]

def f (o : Phase) (x : ℝ) := si x^2*(o.b x-o.a)
def df (o : Phase) (x : ℝ) := si x^2/wm o.d x*(o.I x+o.J x)

theorem df_eq (o : Phase) (x : ℝ) : HasDerivAt o.f (o.df x) x := by
  convert ((dsi x).pow 2).mul ((o.db x).sub_const o.a) using 1 <;> try rfl
  rw [o.trace x,Pi.pow_apply]
  unfold df
  ring

theorem ratio (o : Phase) {x y : ℝ} (h : |sin y|≤2*|sin x|) :
    ‖si y^2/wm o.d y‖ ≤ 16*(|sin x|/o.radius x)^2 := by
  have py := o.radius_pos y
  have px := o.radius_pos x
  have pd := o.pos
  have b : |sin y|/o.radius y ≤ 2*(|sin x|/o.radius x) := by
    rw [←mul_div_assoc,div_le_div_iff₀ py px]
    unfold radius
    linarith [mul_le_mul_of_nonneg_right h pd.le,
      mul_nonneg (abs_nonneg (sin y)) (abs_nonneg (sin x))]
  rw [norm_div,norm_pow,norm_si,←cast_mass,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (o.pos_m y)]
  have a : |sin y|^2/mass o.d y ≤ 4*(|sin y|/o.radius y)^2 := by
    rw [div_pow,←mul_div_assoc,div_le_div_iff₀ (o.pos_m y) (sq_pos_of_pos py)]
    linarith [mul_le_mul_of_nonneg_left (o.mass_lower y) (sq_nonneg |sin y|)]
  linarith [pow_le_pow_left₀ (by positivity) b 2]

theorem local_rad (o : Phase) {μ x y : ℝ} (pm : 0<μ) (h : |sin y|≤2*|sin x|) :
    rad μ o.d y ≤ 2*rad μ o.d x := by
  unfold rad
  linarith [mul_le_mul_of_nonneg_left h pm.le,mul_pos pm o.pos]
end Phase

end

section

namespace Fold
open Real

theorem remove {f g : ℝ → ℝ} (cf : Continuous f) (cg : Continuous g)
    (b : ∀ q, sin q ≠ 0 → f q≤g q) (x : ℝ) : f x≤g x := by
  by_cases z : sin x = 0
  · have w : cos x ≠ 0 := by
      rcases sin_eq_zero_iff_cos_eq.mp z with h|h <;> rw [h] <;> norm_num
    have t : Tendsto (fun h => x+h) (𝓝[>] 0) (𝓝 x) := by
      simpa using (tendsto_const_nhds (x:=x) (f:=𝓝[>] (0:ℝ))).add nhdsWithin_le_nhds
    refine le_of_tendsto_of_tendsto (cf.continuousAt.tendsto.comp t)
      (cg.continuousAt.tendsto.comp t) ?_
    filter_upwards [Ioo_mem_nhdsGT pi_pos] with h u
    have h1 : 0<h := u.1
    have h2 : h<π := u.2
    apply b (x+h)
    rw [sin_add,z,zero_mul,zero_add]
    exact mul_ne_zero w (sin_pos_of_pos_of_lt_pi h1 h2).ne'
  · exact b x z
end Fold

end

section

namespace Phase
open Real Transport
variable {o : Phase} {μ N H : ℝ}

theorem Major.bound_r (s : o.Major μ N H) (x : ℝ) (hx : sin x ≠ 0) :
    o.radius x^2*‖o.r x‖ ≤ 42048*H*rad μ o.d x := by
  obtain ⟨a,z,dist,c⟩ := Fold.nearest x
  let K := 21024*(|sin x|/o.radius x)^2*H*rad μ o.d x
  have h := s.ph
  have p := rad_pos s.pm o.pos.le x
  have pk : 0≤K := by unfold K; positivity
  have b (y : ℝ) (w : |y-a|≤|x-a|) : ‖o.df y‖ ≤ K := by
    have l := ((c y).trans w).trans dist
    unfold df
    rw [norm_mul]
    refine (mul_le_mul (o.ratio l) (s.sum y) (norm_nonneg _) (by positivity)).trans ?_
    unfold K
    linarith [mul_le_mul_of_nonneg_left (o.local_rad s.pm l)
      (show 0≤(|sin x|/o.radius x)^2*H by positivity)]
  have r := (Fold.transport pk o.df_eq b).trans (mul_le_mul_of_nonneg_left dist pk)
  have eq0 : o.f a = 0 := by simp [f,si,z]
  have eqx : o.f x=si x^3*o.r x := by rw [f,o.trace x]; ring
  rw [eq0,eqx,sub_zero,norm_mul,norm_pow,norm_si] at r
  unfold K at r
  rw [div_pow] at r
  have pos := abs_pos.mpr hx
  have rpos := o.radius_pos x
  field_simp at r
  linarith

theorem Major.quotient (s : o.Major μ N H) (rc : Continuous o.r) (x : ℝ) :
    o.radius x^2*‖o.r x‖ ≤ 42048*H*rad μ o.d x := by
  have t := continuous_sin.abs.add (continuous_const (y:=o.d))
  exact Fold.remove ((t.pow 2).mul rc.norm)
    (continuous_const.mul (continuous_const.add (continuous_const.mul t)))
    s.bound_r x

end Phase

end

end MigrationGeometry.Density
