import Migration.Density.Recovery
import Migration.Density.High

/-! Two first-order transport equations and their pointwise estimates. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Density
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

section

namespace Transport

theorem point {a X F : ℂ} {D T μ : ℝ} (_pm : 0<μ) (pt : 0<T)
    (ha : μ≤2*|a.re|) (slow : 2*|D|≤μ*T)
    (crit : 2*(conj X*(a*X+F)).re*T-‖X‖^2*D=0) :
    μ*‖X‖≤4*‖F‖ := by
  have x : (conj X*(a*X+F)).re=a.re*‖X‖^2+(conj X*F).re := by
    rw [mul_add,Complex.add_re,←mul_assoc,mul_comm (conj X) a,
      mul_assoc,Complex.conj_mul',←Complex.ofReal_pow]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  rw [x] at crit
  have n := Complex.abs_re_le_norm (conj X*F)
  rw [norm_mul,RCLike.norm_conj] at n
  by_cases hx : X=0
  · simp [hx,norm_nonneg]
  have u := norm_pos_iff.mpr hx
  have h : μ*T ≤ 2*|2*a.re*T-D| := by
    have c := abs_add_le (2*a.re*T-D) D
    rw [sub_add_cancel,abs_mul (2*a.re),abs_of_pos pt,abs_mul,
      abs_of_pos (show 0<(2:ℝ) by norm_num)] at c
    linarith [mul_le_mul_of_nonneg_right ha pt.le]
  have q : |2*a.re*T-D| *‖X‖^2≤2*‖X‖*‖F‖*T := by
    have y : (2*a.re*T-D)*‖X‖^2= -2*(conj X*F).re*T := by linarith
    have e := congrArg abs y
    rw [abs_mul,abs_of_nonneg (sq_nonneg ‖X‖),abs_mul,abs_of_pos pt,abs_mul,abs_neg,
      abs_of_pos (show 0<(2:ℝ) by norm_num)] at e
    linarith [mul_le_mul_of_nonneg_right n pt.le]
  apply le_of_mul_le_mul_right _ (mul_pos u pt)
  linarith [mul_le_mul_of_nonneg_right h (sq_nonneg ‖X‖)]
theorem peak {a : ℂ} {X F : ℝ → ℂ} {T D : ℝ → ℝ} {μ P : ℝ}
    (pm : 0<μ) (pt : ∀ x, 0<T x) (ha : μ≤2*|a.re|)
    (per : P≠0) (px : Function.Periodic X P) (pT : Function.Periodic T P)
    (dx : ∀ x, HasDerivAt X (a*X x+F x) x)
    (dt : ∀ x, HasDerivAt T (D x) x)
    (slow : ∀ x, 2*|D x|≤μ*T x) :
    ∃ t, ∀ x, (μ*‖X x‖)^2*T t ≤ (4*‖F t‖)^2*T x := by
  have d (x : ℝ) :
      HasDerivAt (fun u => ‖X u‖^2/T u)
        ((2*(conj (X x)*(a*X x+F x)).re*T x-‖X x‖^2*D x)/T x^2) x :=
    (Oscillator.square_d (dx x)).div (dt x) (pt x).ne'
  obtain ⟨t,h,m⟩ := TwoExtrema.top
    (f:=fun x => ‖X x‖^2/T x) (fun x => by simp only [px x,pT x]) per d
  have z := point pm (pt t) ha (slow t)
    ((div_eq_zero_iff.mp h).resolve_right (pow_ne_zero 2 (pt t).ne'))
  refine ⟨t,fun x => ?_⟩
  have b := (div_le_div_iff₀ (pt x) (pt t)).mp (m x)
  have c := pow_le_pow_left₀ (by positivity) z 2
  linarith [mul_le_mul_of_nonneg_left b (sq_nonneg μ),
    mul_le_mul_of_nonneg_right c (pt x).le]
end Transport

end

section

namespace Transport
open Real

def rad (μ d q : ℝ) := 1+μ*(|sin q|+d)
def T (μ d q : ℝ) := (4+μ*d)^2+(μ*sin q)^2

variable {μ d : ℝ}

theorem rad_pos (pm : 0<μ) (pd : 0≤d) (q : ℝ) : 0<rad μ d q := by unfold rad; positivity

theorem pos (pm : 0<μ) (pd : 0≤d) (q : ℝ) : 0<T μ d q := by unfold T; positivity

theorem rad_square (pm : 0<μ) (pd : 0≤d) (q : ℝ) :
    rad μ d q^2 ≤ 2*T μ d q ∧ T μ d q ≤ 16*rad μ d q^2 := by
  unfold rad T
  have sq : (μ*|sin q|)^2=(μ*sin q)^2 := by rw [mul_pow,sq_abs,mul_pow]
  have a : 0≤μ*|sin q| := by positivity
  have b : 0≤μ*d := by positivity
  have h := sq_nonneg (1+μ*d-μ*|sin q|)
  constructor <;> linarith [mul_nonneg a b,sq_nonneg (μ*d),sq_nonneg (μ*sin q)]

theorem dT (μ d q : ℝ) : HasDerivAt (T μ d) (2*μ^2*sin q*cos q) q := by
  convert (((Real.hasDerivAt_sin q).const_mul μ).pow 2).const_add ((4+μ*d)^2)
    using 1 <;> try rfl
  ring

theorem slow (pm : 0<μ) (pd : 0≤d) (q : ℝ) : 2*|2*μ^2*sin q*cos q| ≤ μ*T μ d q := by
  rw [abs_mul,abs_mul,abs_of_pos (by positivity : 0<2*μ^2)]
  unfold T
  have a : 4*μ*|sin q| ≤ (4+μ*d)^2+(μ*sin q)^2 := by
    have sq : (μ*|sin q|)^2=(μ*sin q)^2 := by rw [mul_pow,sq_abs,mul_pow]
    linarith [sq_nonneg (2-μ*|sin q|),show 0≤μ*d by positivity, sq_nonneg (μ*d)]
  linarith [mul_le_mul_of_nonneg_left a pm.le,
    mul_le_mul_of_nonneg_left (Real.abs_cos_le_one q) (by positivity : 0≤2*μ^2*|sin q|)]
end Transport

end

section

namespace Transport
open Real

theorem estimate {a : ℂ} {X F : ℝ → ℂ} {μ d N : ℝ}
    (pm : 0<μ) (pd : 0≤d) (pn : 0≤N) (ha : μ≤2*|a.re|)
    (px : Function.Periodic X (2*π))
    (dx : ∀ x, HasDerivAt X (a*X x+F x) x)
    (force : ∀ x, ‖F x‖≤N*rad μ d x) :
    ∀ x, μ*‖X x‖≤24*N*rad μ d x := by
  have pT : Function.Periodic (T μ d) (2*π) :=
    fun x => by simp only [T,Real.sin_periodic x]
  obtain ⟨t,h⟩ := peak pm (pos pm pd) ha (by positivity) px pT dx (dT μ d) (slow pm pd)
  intro x
  have emp := pos pm pd t
  have emx := pos pm pd x
  have b : (4*‖F t‖)^2≤32*N^2*T μ d t := by
    linarith [pow_le_pow_left₀ (norm_nonneg _) (force t) 2,
      mul_le_mul_of_nonneg_left (rad_square pm pd t).1 (sq_nonneg N)]
  have h1 : (μ*‖X x‖)^2 ≤ 32*N^2*T μ d x := by
    apply le_of_mul_le_mul_right _ emp
    linarith [h x,mul_le_mul_of_nonneg_right b emx.le]
  have h2 : (μ*‖X x‖)^2 ≤ (24*N*rad μ d x)^2 := by
    linarith [mul_le_mul_of_nonneg_left (rad_square pm pd x).2 (sq_nonneg N),
      sq_nonneg (N*rad μ d x)]
  have := rad_pos pm pd x
  exact (sq_le_sq₀ (by positivity) (by positivity)).mp h2
end Transport

end

section

namespace Transport
open Real
variable {μ d N : ℝ} {z : ℂ} {p R H P : ℝ → ℂ}

/-- Independent of d, including the massless case d = 0. -/
theorem pair (pm : 0<μ) (pd : 0≤d) (pn : 0≤N)
    (hz : z.re=1/2) (m : μ^2=1+|z.im|) (pp : Function.Periodic p (2*π))
    (pr : Function.Periodic R (2*π))
    (dp : ∀ x, HasDerivAt p (R x-P x) x)
    (dr : ∀ x, HasDerivAt R (z*p x-H x) x)
    (h : ∀ x, ‖H x‖+μ*‖P x‖≤N*rad μ d x) :
    ∀ x, μ*‖R x‖ ≤ 24*N*rad μ d x ∧ ‖z*p x‖ ≤ 24*N*rad μ d x := by
  have one (a : ℂ) (ha : a^2=z) :
      ∀ x, μ*‖R x+a*p x‖≤24*N*rad μ d x := by
    obtain ⟨u,l⟩ := Root.size hz m pm ha
    apply estimate (F:=fun x => -H x-a*P x) pm pd pn l
    · intro x
      simp only [pp x,pr x]
    · intro x
      convert (dr x).add ((dp x).const_mul a) using 1 <;> try rfl
      rw [←ha]
      ring
    · intro x
      refine (norm_sub_le _ _).trans ?_
      rw [norm_neg,norm_mul]
      exact (add_le_add_right (mul_le_mul_of_nonneg_right u (norm_nonneg _)) _).trans (h x)
  obtain ⟨a,ha⟩ := Root.choose z
  have u := (Root.size hz m pm ha).1
  intro x
  have s := one a ha x
  have t := one (-a) (by rw [neg_sq,ha]) x
  have a1 := norm_add_le (R x+a*p x) (R x+ -a*p x)
  have a2 := norm_sub_le (R x+a*p x) (R x+ -a*p x)
  rw [show R x+a*p x+(R x+ -a*p x)=2*R x by ring,norm_mul,Complex.norm_two] at a1
  rw [show R x+a*p x-(R x+ -a*p x)=2*(a*p x) by ring,norm_mul,Complex.norm_two] at a2
  constructor
  · linarith [mul_le_mul_of_nonneg_left a1 pm.le]
  · rw [←ha,pow_two,mul_assoc,norm_mul]
    linarith [mul_le_mul_of_nonneg_left a2 pm.le,
      mul_le_mul_of_nonneg_right u (norm_nonneg (a*p x))]
end Transport

end

end MigrationGeometry.Density
