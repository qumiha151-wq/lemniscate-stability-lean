import Migration.Drift.Law

/-! Real trigonometric modes and their quadratic density interaction. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Drift
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

section

open MeasureTheory Real
open scoped Interval

/-- A real mode A cos(k x + θ) with positive integer frequency. -/
structure Mode where
  k : ℕ
  hk : 0 < k
  a : ℝ
  θ : ℝ

namespace Mode
variable (m : Mode)

def w : ℝ := m.k
def angle (x : ℝ) := m.w * x + m.θ
def amp (t s : ℝ) := m.a * exp (-(m.w^2)*t - m.w^4*s)

def graph (t s x : ℝ) := m.amp t s * cos (m.angle x)
def z (t x : ℝ) := (-m.w * m.amp t 0) * sin (m.angle x)
def u (t s x : ℝ) := (-(m.w^2) * m.amp t s) * cos (m.angle x)
def ux (t s x : ℝ) := (m.w^3 * m.amp t s) * sin (m.angle x)
def uxx (t s x : ℝ) := (m.w^4 * m.amp t s) * cos (m.angle x)
def uxxx (t s x : ℝ) := (-(m.w^5) * m.amp t s) * sin (m.angle x)
def u4 (t s x : ℝ) := (-(m.w^6) * m.amp t s) * cos (m.angle x)

theorem one : 1 ≤ m.w := Nat.one_le_cast.mpr m.hk
theorem pos : 0 < m.w := Nat.cast_pos.mpr m.hk

theorem dangle (x : ℝ) : HasDerivAt m.angle m.w x := by
  exact (((hasDerivAt_id' x).const_mul m.w).add_const m.θ).congr_deriv (mul_one _)

theorem cp : cos (m.angle (2*π)) = cos (m.angle 0) := by
  simp only [angle, w, mul_zero, add_zero, add_comm _ m.θ]
  simpa only [Int.cast_natCast] using Real.cos_periodic.int_mul (m.k:ℤ) m.θ

theorem sp : sin (m.angle (2*π)) = sin (m.angle 0) := by
  simp only [angle, w, mul_zero, add_zero, add_comm _ m.θ]
  simpa only [Int.cast_natCast] using Real.sin_periodic.int_mul (m.k:ℤ) m.θ

theorem amp_t (t s : ℝ) :
    HasDerivAt (fun y => m.amp y s) (-(m.w^2) * m.amp t s) t := by
  refine ((((hasDerivAt_id' t).const_mul (-(m.w^2))).sub_const (m.w^4*s)).exp.const_mul
    m.a).congr_deriv ?_
  unfold amp; ring

theorem amp_s (t s : ℝ) :
    HasDerivAt (m.amp t) (-(m.w^4) * m.amp t s) s := by
  refine ((((hasDerivAt_id' s).const_mul (m.w^4)).const_sub (-(m.w^2)*t)).exp.const_mul
    m.a).congr_deriv ?_
  unfold amp; ring

theorem graph_x (t x : ℝ) : HasDerivAt (m.graph t 0) (m.z t x) x := by
  refine ((m.dangle x).cos.const_mul (m.amp t 0)).congr_deriv ?_
  unfold z; ring

theorem z_x (t x : ℝ) : HasDerivAt (m.z t) (m.u t 0 x) x := by
  refine ((m.dangle x).sin.const_mul (-m.w * m.amp t 0)).congr_deriv ?_
  unfold u; ring

theorem spatial (t s : ℝ) :
    Spatial (2*π) (m.u t s) (m.ux t s) (m.uxx t s) (m.uxxx t s) (m.u4 t s) := by
  refine ⟨fun x => ?_,fun x => ?_,fun x => ?_,fun x => ?_,?_,?_,?_,?_,?_⟩
  · refine ((m.dangle x).cos.const_mul (-(m.w^2)*m.amp t s)).congr_deriv ?_
    unfold ux; ring
  · refine ((m.dangle x).sin.const_mul (m.w^3*m.amp t s)).congr_deriv ?_
    unfold uxx; ring
  · refine ((m.dangle x).cos.const_mul (m.w^4*m.amp t s)).congr_deriv ?_
    unfold uxxx; ring
  · refine ((m.dangle x).sin.const_mul (-(m.w^5)*m.amp t s)).congr_deriv ?_
    unfold u4; ring
  · unfold u4 angle; fun_prop
  · rw [u,u,m.cp]
  · rw [ux,ux,m.sp]
  · rw [uxx,uxx,m.cp]
  · rw [uxxx,uxxx,m.sp]

theorem heat (t s x : ℝ) : HasDerivAt (fun y => m.u y s x) (m.uxx t s x) t := by
  refine (((m.amp_t t s).const_mul (-(m.w^2))).mul_const (cos (m.angle x))).congr_deriv ?_
  unfold uxx; ring

theorem second (t s x : ℝ) : HasDerivAt (fun y => m.uxx y s x) (m.u4 t s x) t := by
  refine (((m.amp_t t s).const_mul (m.w^4)).mul_const (cos (m.angle x))).congr_deriv ?_
  unfold u4; ring

theorem biharmonic (t s x : ℝ) : HasDerivAt (fun y => m.u t y x) (-m.u4 t s x) s := by
  refine (((m.amp_s t s).const_mul (-(m.w^2))).mul_const (cos (m.angle x))).congr_deriv ?_
  unfold u4; ring

end Mode

end

section

open MeasureTheory Real
open scoped Interval

namespace Mode

variable (m n : Mode)

/-- Heat-age decay rate of a quadratic interaction. -/
def rate := m.w^2 + n.w^2
def weight (k : ℝ) := k^2 / (rate m n + k^2)
def b (t : ℝ) := m.w * n.w / 2 * (m.amp t 0 * n.amp t 0)

def v (t x : ℝ) := b m n t *
    (weight m n (m.w-n.w) * cos (m.angle x-n.angle x) -
     weight m n (m.w+n.w) * cos (m.angle x+n.angle x))

def vx (t x : ℝ) := b m n t *
    (-(weight m n (m.w-n.w)*(m.w-n.w)) * sin (m.angle x-n.angle x) +
       weight m n (m.w+n.w)*(m.w+n.w) * sin (m.angle x+n.angle x))

def vxx (t x : ℝ) := b m n t *
    (-(weight m n (m.w-n.w)*(m.w-n.w)^2) * cos (m.angle x-n.angle x) +
       weight m n (m.w+n.w)*(m.w+n.w)^2 * cos (m.angle x+n.angle x))

theorem v_x (t x : ℝ) : HasDerivAt (v m n t) (vx m n t x) x := by
  have hm := ((m.dangle x).sub (n.dangle x)).cos.const_mul (weight m n (m.w-n.w))
  have hp := ((m.dangle x).add (n.dangle x)).cos.const_mul (weight m n (m.w+n.w))
  refine ((hm.sub hp).const_mul (b m n t)).congr_deriv ?_
  simp only [vx,Pi.sub_apply,Pi.add_apply]; ring

theorem vx_x (t x : ℝ) : HasDerivAt (vx m n t) (vxx m n t x) x := by
  have hm := ((m.dangle x).sub (n.dangle x)).sin.const_mul (-(weight m n (m.w-n.w)*(m.w-n.w)))
  have hp := ((m.dangle x).add (n.dangle x)).sin.const_mul (weight m n (m.w+n.w)*(m.w+n.w))
  refine ((hm.add hp).const_mul (b m n t)).congr_deriv ?_
  simp only [vxx,Pi.sub_apply,Pi.add_apply]; ring

theorem v_p (t : ℝ) : v m n t (2*π) = v m n t 0 := by
  simp only [v,Real.cos_sub,Real.cos_add,m.cp,m.sp,n.cp,n.sp]

theorem vx_p (t : ℝ) : vx m n t (2*π) = vx m n t 0 := by
  simp only [vx,Real.sin_sub,Real.sin_add,m.cp,m.sp,n.cp,n.sp]

theorem rate_pos : 0 < rate m n := by
  have hm := m.pos
  unfold rate
  positivity

theorem weight_eq (k : ℝ) : (rate m n + k^2) * weight m n k = k^2 := by
  have hp := rate_pos m n
  exact mul_div_cancel₀ _ (show rate m n + k^2 ≠ 0 by positivity)

theorem b_t (t : ℝ) : HasDerivAt (b m n) (-rate m n * b m n t) t := by
  refine (((m.amp_t t 0).mul (n.amp_t t 0)).const_mul (m.w*n.w/2)).congr_deriv ?_
  unfold b rate; ring

theorem force (t x : ℝ) :
    -rate m n * v m n t x + vxx m n t x =
      2 * m.u t 0 x * n.u t 0 x + m.z t x * n.ux t 0 x + m.ux t 0 x * n.z t x := by
  calc
    _ = b m n t * (-(m.w-n.w)^2 * cos (m.angle x-n.angle x) +
        (m.w+n.w)^2 * cos (m.angle x+n.angle x)) := by
      unfold v vxx
      linear_combination
        -(b m n t * cos (m.angle x-n.angle x)) * weight_eq m n (m.w-n.w)
        + (b m n t * cos (m.angle x+n.angle x)) * weight_eq m n (m.w+n.w)
    _ = _ := by
      rw [Real.cos_sub, Real.cos_add]
      unfold b u z ux; ring

theorem v_t (t x : ℝ) :
    HasDerivAt (fun y => v m n y x)
      (-vxx m n t x + 2 * m.u t 0 x * n.u t 0 x + m.z t x * n.ux t 0 x +
        m.ux t 0 x * n.z t x) t := by
  have e : HasDerivAt (fun y => v m n y x) (-rate m n * v m n t x) t := by
    unfold v
    refine ((b_t m n t).mul_const _).congr_deriv ?_
    ring
  refine e.congr_deriv ?_
  linarith only [force m n t x]

end Mode

end

section

open MeasureTheory Real
open scoped Interval

namespace Mode

variable (m n : Mode)

theorem amp_decay {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    |m.amp t s| ≤ |m.a| * exp (-t) * exp (-s) := by
  have l2 : 1 ≤ m.w^2 := one_le_pow₀ m.one
  have l4 : 1 ≤ m.w^4 := one_le_pow₀ m.one
  rw [amp,abs_mul,abs_of_pos (exp_pos _),mul_assoc,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right l2 ht, mul_le_mul_of_nonneg_right l4 hs]

theorem amp_bound {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) : |m.amp t s| ≤ |m.a| :=
  (m.amp_decay ht hs).trans ((mul_le_of_le_one_right (by positivity)
    (exp_le_one hs)).trans (mul_le_of_le_one_right (abs_nonneg _) (exp_le_one ht)))

def scale := (m.w^2 + m.w^4 + m.w^6) * |m.a|
def joint := |m.w*n.w/2| * (|m.a| * |n.a|) *
  (|weight m n (m.w-n.w)| + |weight m n (m.w+n.w)|)

theorem scale_nn : 0 ≤ m.scale := by unfold scale; positivity
theorem joint_nn : 0 ≤ joint m n := by unfold joint; positivity

theorem cos_le (c a : ℝ) : |c * cos a| ≤ |c| := by
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

theorem bu {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (x : ℝ) :
    |m.u t s x| ≤ m.scale * exp (-t) * exp (-s) := by
  refine (cos_le _ _).trans ?_
  rw [abs_mul,abs_neg,abs_of_nonneg (sq_nonneg _)]
  have h : m.w^2 ≤ m.w^2 + m.w^4 + m.w^6 :=
    (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  exact (mul_le_mul h (m.amp_decay ht hs) (abs_nonneg _)
    (by positivity)).trans_eq (by unfold scale; ring)

theorem bxx {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (x : ℝ) :
    |m.uxx t s x| ≤ m.scale := by
  refine (cos_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (show 0 ≤ m.w^4 by positivity)]
  have h : m.w^4 ≤ m.w^2 + m.w^4 + m.w^6 :=
    (le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  exact mul_le_mul h (m.amp_bound ht hs) (abs_nonneg _) (by positivity)

theorem b4 {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (x : ℝ) :
    |m.u4 t s x| ≤ m.scale := by
  refine (cos_le _ _).trans ?_
  rw [abs_mul,abs_neg,abs_of_nonneg (show 0 ≤ m.w^6 by positivity)]
  have h : m.w^6 ≤ m.w^2 + m.w^4 + m.w^6 := le_add_of_nonneg_left (by positivity)
  exact mul_le_mul h (m.amp_bound ht hs) (abs_nonneg _) (by positivity)

theorem bv {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    |v m n t x| ≤ joint m n := by
  rw [v,b,joint,abs_mul,abs_mul,abs_mul]
  refine mul_le_mul (mul_le_mul_of_nonneg_left
    (mul_le_mul (m.amp_bound ht le_rfl) (n.amp_bound ht le_rfl) (abs_nonneg _) (abs_nonneg _))
    (abs_nonneg _)) ?_ (abs_nonneg _) (by positivity)
  exact (abs_sub _ _).trans (add_le_add (cos_le _ _) (cos_le _ _))

end Mode

end

end MigrationGeometry.Drift
