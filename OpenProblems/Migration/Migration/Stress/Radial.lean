import Migration.Stress.Material
import Mathlib.Analysis.InnerProductSpace.Calculus
import Migration.Stress.Balance

/-! Regularized inverse distance on an immersed curve. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Stress
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

section

open Real MeasureTheory
open scoped Interval

/-- Inverse distance regularized at length 1/a. -/
def radial (a : ℝ) (x : ℂ) := (Real.sqrt (1+a^2*‖x‖^2))⁻¹
def radialD (a : ℝ) (x v : ℂ) := -a^2*radial a x^3*inner ℝ x v

theorem radial_pos (a : ℝ) (x : ℂ) : 0 < radial a x := by unfold radial; positivity
theorem radial_zero (a : ℝ) : radial a 0 = 1 := by simp [radial]
theorem radial_le (a : ℝ) (x : ℂ) : radial a x ≤ 1 := by
  have h : 1 ≤ Real.sqrt (1+a^2*‖x‖^2) := by
    simpa using Real.sqrt_le_sqrt
      (show (1:ℝ) ≤ 1+a^2*‖x‖^2 by exact le_add_of_nonneg_right (by positivity))
  exact inv_le_one_of_one_le₀ h

theorem radial_distance (a : ℝ) (x : ℂ) : a*‖x‖*radial a x ≤ 1 := by
  unfold radial
  rw [← div_eq_mul_inv,div_le_iff₀ (by positivity),one_mul]
  apply le_of_sq_le_sq _ (by positivity)
  rw [Real.sq_sqrt (by positivity),mul_pow]
  linarith

theorem radial_proj {a : ℝ} (ha : 0 < a) {x v : ℂ} (hv : ‖v‖ = 1) :
    a*radial a x*|inner ℝ x v| ≤ 1 := by
  have h := abs_real_inner_le_norm x v
  rw [hv,mul_one] at h
  linarith only [mul_le_mul_of_nonneg_left h (mul_pos ha (radial_pos a x)).le,radial_distance a x]

theorem radial_first {a : ℝ} (ha : 0 < a) {x v : ℂ} (hv : ‖v‖ = 1) :
    |radialD a x v| ≤ a*radial a x^2 := by
  have u := radial_pos a x
  rw [radialD,abs_mul,abs_mul,abs_neg,abs_of_nonneg (sq_nonneg a),abs_of_pos (pow_pos u _)]
  linarith only [mul_le_mul_of_nonneg_left (radial_proj (x:=x) ha hv)
    (show 0 ≤ a*radial a x^2 by positivity)]

theorem radial_deriv {f : ℝ → ℂ} {v : ℂ} {s : ℝ} (a : ℝ) (df : HasDerivAt f v s) :
    HasDerivAt (fun t => radial a (f t)) (radialD a (f s) v) s := by
  have h : 0 < 1+a^2*‖f s‖^2 := by positivity
  apply (((df.norm_sq.const_mul (a^2)).const_add 1).sqrt h.ne' |>.inv
    (Real.sqrt_pos.mpr h).ne').congr_deriv
  dsimp only [radialD,radial]
  field_simp

theorem radial_cont (a : ℝ) : Continuous (radial a) :=
  ((continuous_const.add ((continuous_id.norm.pow 2).const_mul (a^2))).sqrt).inv₀
    (fun x => (Real.sqrt_pos.mpr (show 0 < 1+a^2*‖x‖^2 by positivity)).ne')

theorem radialD_cont {X : Type*} [TopologicalSpace X] {f g : X → ℂ}
    (a : ℝ) (cf : Continuous f) (cg : Continuous g) :
    Continuous (fun x => radialD a (f x) (g x)) :=
  ((((radial_cont a).comp cf).pow 3).const_mul _).mul (cf.inner cg)

theorem radial_second {a k : ℝ} (ha : 0 < a) {x v n : ℂ} (hv : ‖v‖ = 1) (hn : ‖n‖ = 1) :
    |-3*a^2*radial a x^2*radialD a x v*inner ℝ x v -
      a^2*radial a x^3 + k*radialD a x n| ≤ 4*a^2*radial a x^3+a*radial a x^2*|k| := by
  have u := radial_pos a x
  have r : |-3*a^2*radial a x^2*radialD a x v*inner ℝ x v| ≤ 3*a^2*radial a x^3 := by
    have e := mul_le_mul (radial_first (x:=x) ha hv) (radial_proj (x:=x) ha hv)
      (by positivity) (by positivity)
    rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg a),abs_of_nonneg (sq_nonneg (radial a x))]
    rw [abs_neg,abs_of_pos (by norm_num : (0:ℝ)<3)]
    linarith only [mul_le_mul_of_nonneg_left e (show 0 ≤ a*radial a x by positivity)]
  refine (abs_add_le _ _).trans ((add_le_add_left (abs_sub _ _) _).trans ?_)
  rw [abs_of_nonneg (show 0 ≤ a^2*radial a x^3 by positivity),abs_mul k]
  linarith only [r,mul_le_mul_of_nonneg_left (radial_first (x:=x) ha hn) (abs_nonneg k)]

end

section

open Real MeasureTheory
open scoped Interval

def Motion.ball (m : Motion) (a : ℝ) (z : ℂ) (t : ℝ) : Window where
  u s := radial a (m.γ t s-z)
  du s := radialD a (m.γ t s-z) (m.T t s)
  η s := radialD a (m.γ t s-z) (m.N t s)
  ddu s := -3*a^2*radial a (m.γ t s-z)^2*radialD a (m.γ t s-z) (m.T t s)*
    inner ℝ (m.γ t s-z) (m.T t s) - a^2*radial a (m.γ t s-z)^3 +
    m.K t s*radialD a (m.γ t s-z) (m.N t s)

namespace Flow
variable {m : Motion} {S : ℝ} (h : Flow m S)
include h

theorem ball_s {t : ℝ} (ht : t ∈ Icc 0 S) (a : ℝ) (z : ℂ) (s : ℝ) :
    HasDerivAt (m.ball a z t).u ((m.ball a z t).du s) s :=
  radial_deriv a ((h.dx t ht s).sub_const z)

theorem ball_ss {t : ℝ} (ht : t ∈ Icc 0 S) (a : ℝ) (z : ℂ) (s : ℝ) :
    HasDerivAt (m.ball a z t).du ((m.ball a z t).ddu s) s := by
  have d := ((h.dx t ht s).sub_const z).inner ℝ (m.T_s t s)
  have b := (((h.ball_s ht a z s).pow 3).const_mul (-a^2)).mul d
  apply b.congr_deriv
  dsimp only [Motion.ball,Pi.pow_apply]
  rw [← Complex.real_smul,real_inner_smul_right,real_inner_self_eq_norm_sq,h.T_unit ht]
  unfold radialD
  norm_num
  ring

theorem ball_c2 (a : ℝ) (z : ℂ) (t : ℝ) :
    Continuous (m.ball a z t).ddu := by
  have c : Continuous (fun s => m.γ t s-z) :=
    (h.cx.comp (continuous_const.prodMk continuous_id)).sub continuous_const
  have ct : Continuous (m.T t) := h.cT.comp (continuous_const.prodMk continuous_id)
  have cn : Continuous (m.N t) := h.cN.comp (continuous_const.prodMk continuous_id)
  have r := (radial_cont a).comp c
  exact (((((r.pow 2).const_mul (-3*a^2)).mul (radialD_cont a c ct)).mul (c.inner ct)).sub
    ((r.pow 3).const_mul _)).add ((m.p t).ck.mul (radialD_cont a c cn))

theorem ball_valid {t : ℝ} (ht : t ∈ Icc 0 S) {a : ℝ} (ha : 0 < a) (z : ℂ) :
    Valid (m.p t) (m.ball a z t) (m.L t) a := by
  have c : Continuous (fun s => m.γ t s-z) :=
    (h.cx.comp (continuous_const.prodMk continuous_id)).sub continuous_const
  have cn : Continuous (m.N t) := h.cN.comp (continuous_const.prodMk continuous_id)
  refine ⟨h.loop ht,ha,?_,h.ball_s ht a z,h.ball_ss ht a z,h.ball_c2 a z t,
    radialD_cont a c cn,fun _ => ⟨radial_pos _ _,radial_le _ _⟩,
    fun s => radial_first ha (h.T_unit ht s),fun s => radial_first ha (h.N_unit ht s),
    fun s => radial_second ha (h.T_unit ht s) (h.N_unit ht s)⟩
  intro s
  simp only [Motion.ball,h.closed t ht s]

theorem ball_t {t : ℝ} (ht : t ∈ Ioo 0 S) (a : ℝ) (z : ℂ) (q : ℝ) :
    HasDerivAt (fun u => (m.ball a z u).u (q*m.L u))
      ((m.ball a z t).dot m t (q*m.L t)) t := by
  apply (radial_deriv a ((h.free t ht q).sub_const z)).congr_deriv
  dsimp only [Motion.ball,mat,Motion.vel,Window.dot,radialD]
  rw [inner_sub_right,← Complex.real_smul,← Complex.real_smul,
    real_inner_smul_right,real_inner_smul_right]
  ring

theorem radial_watch {a : ℝ} (ha : 0 < a) (z : ℂ) : Watch m (m.ball a z) S a := by
  have c : Joint (fun t s => m.γ t s-z) := h.cx.sub continuous_const
  exact ⟨h,fun _ ht => h.ball_valid ht ha z,(radial_cont a).comp c,
    radialD_cont a c h.cT,radialD_cont a c h.cN,fun _ ht => h.ball_t ht a z⟩

end Flow

end

end MigrationGeometry.Stress
