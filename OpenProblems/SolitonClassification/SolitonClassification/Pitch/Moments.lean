import SolitonClassification.Threshold.Curves

/-! # Periodic moment identities and a bounded tangential section -/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Pitch

/-- Periodic curvature and force coordinates. The normalization of scale
is imposed separately, leaving the equations valid at every scale. -/
structure Orbit (a b : ℝ) where
  k : ℝ → ℝ
  v : ℝ → ℝ
  F : ℝ → ℝ
  G : ℝ → ℝ
  dk : ∀ s, HasDerivAt k (v s) s
  dv : ∀ s, HasDerivAt v (F s-k s^3/2) s
  dF : ∀ s, HasDerivAt F (k s*G s-b) s
  dG : ∀ s, HasDerivAt G (a-k s*F s) s
  period : ℝ
  pos : 0 < period
  pk : Function.Periodic k period
  pv : Function.Periodic v period
  pF : Function.Periodic F period
  pG : Function.Periodic G period
  moving : ∃ s, v s ≠ 0

namespace Orbit
variable {a b : ℝ} (z : Orbit a b)

def u (s : ℝ) := z.k s^2/2
def S (s : ℝ) := z.u s^2 + z.v s^2
def D (s : ℝ) := z.u s*z.G s - z.v s*z.F s - b*z.k s
def C (s : ℝ) := z.u s*z.F s + z.v s*z.G s - a*z.k s
def R (s : ℝ) := z.F s^2+z.G s^2

structure Normalized : Prop where
  le : ∀ s, z.S s ≤ 1
  attains : ∃ s, z.S s = 1

theorem periodic_S : Function.Periodic z.S z.period := fun s => by simp [S,u,z.pk s,z.pv s]
theorem periodic_D : Function.Periodic z.D z.period := fun s => by
  simp [D,u,z.pk s,z.pv s,z.pG s,z.pF s]

theorem du (s) : HasDerivAt z.u (z.k s*z.v s) s := by
  apply (((z.dk s).pow 2).div_const 2).congr_deriv
  ring

theorem dS (s) : HasDerivAt z.S (2*z.v s*z.F s) s := by
  apply (((z.du s).pow 2).add ((z.dv s).pow 2)).congr_deriv
  unfold u
  ring

theorem dD (s) : HasDerivAt z.D (a*z.u s-z.F s^2) s := by
  apply ((((z.du s).mul (z.dG s)).sub ((z.dv s).mul (z.dF s))).sub
    ((z.dk s).const_mul b)).congr_deriv
  unfold u
  ring

theorem dC (s) : HasDerivAt z.C (-b*z.u s+z.F s*z.G s) s := by
  apply ((((z.du s).mul (z.dF s)).add ((z.dv s).mul (z.dG s))).sub
    ((z.dk s).const_mul a)).congr_deriv
  unfold u
  ring

theorem dR (s) : HasDerivAt z.R (2*(a*z.G s-b*z.F s)) s := by
  apply (((z.dF s).pow 2).add ((z.dG s).pow 2)).congr_deriv
  ring

end Orbit

end ClosedSimilarity.Pitch

namespace ClosedSimilarity.Pitch

variable {L : ℝ}
theorem peak {f : ℝ → ℝ} (hf : Continuous f) (p : Function.Periodic f L) (l : 0 < L) :
    ∃ s, ∀ t, f t ≤ f s := by
  obtain ⟨s,_,u⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr l.le) hf.continuousOn
  refine ⟨s,fun t => ?_⟩
  have d := Int.floor_le (t/L)
  have e := Int.lt_floor_add_one (t/L)
  have j : t + (-⌊t/L⌋) • L ∈ Icc 0 L := by
    rw [zsmul_eq_mul, Int.cast_neg]
    exact ⟨by linarith [(le_div_iff₀ l).mp d],by linarith [(div_lt_iff₀ l).mp e]⟩
  exact (p.zsmul (-⌊t/L⌋) t) ▸ u j

theorem secant {f f' : ℝ → ℝ} (h : ∀ x, HasDerivAt f (f' x) x) {s t : ℝ} (l : s < t) :
    ∃ x ∈ Ioo s t, f t - f s = f' x * (t-s) := by
  have a : Differentiable ℝ f := fun x => (h x).differentiableAt
  obtain ⟨x,hx,k⟩ := exists_deriv_eq_slope f l a.continuous.continuousOn a.differentiableOn
  rw [(h x).deriv] at k
  exact ⟨x,hx,((eq_div_iff (sub_pos.mpr l).ne').mp k).symm⟩

theorem cont {f f' : ℝ → ℝ} (d : ∀ s, HasDerivAt f (f' s) s) : Continuous f :=
  continuous_iff_continuousAt.mpr fun s => (d s).continuousAt

theorem growth {f f' : ℝ → ℝ} {s t q : ℝ} (d : ∀ x, HasDerivAt f (f' x) x)
    (l : s ≤ t) (m : ∀ x ∈ Icc s t, f' x ≤ q) : f t - f s ≤ q*(t-s) := by
  rcases l.eq_or_lt with rfl|v
  · simp
  obtain ⟨x,b,k⟩ := secant d v
  rw [k]
  exact mul_le_mul_of_nonneg_right (m x (Ioo_subset_Icc_self b)) (sub_nonneg.mpr l)

theorem oscillation {f f' : ℝ → ℝ} {s t q : ℝ} (d : ∀ x, HasDerivAt f (f' x) x)
    (l : s ≤ t) (m : ∀ x ∈ Icc s t, |f' x| ≤ q) : |f t - f s| ≤ q*(t-s) := by
  rcases l.eq_or_lt with rfl|v
  · simp
  obtain ⟨x,b,k⟩ := secant d v
  rw [k,abs_mul,abs_of_pos (sub_pos.mpr v)]
  exact mul_le_mul_of_nonneg_right (m x (Ioo_subset_Icc_self b)) (sub_nonneg.mpr l)

theorem product_bound {x y r t : ℝ} (p : |x| ≤ r) (q : |y| ≤ t) : |x*y| ≤ r*t := by
  rw [abs_mul]
  exact mul_le_mul p q (abs_nonneg _) ((abs_nonneg _).trans p)

end ClosedSimilarity.Pitch

namespace ClosedSimilarity.Pitch

namespace Orbit
variable {a b : ℝ} (z : Orbit a b)

theorem dKv (s) :
    HasDerivAt (fun t => z.k t*z.v t) (z.S s-3*z.u s^2+z.k s*z.F s) s := by
  apply ((z.dk s).mul (z.dv s)).congr_deriv
  unfold S u
  ring

theorem smooth_G (s) :
    HasDerivAt (fun t => z.G t+z.k t*z.v t) (a+z.S s-3*z.u s^2) s := by
  apply ((z.dG s).add (z.dKv s)).congr_deriv
  ring

def momentum (s : ℝ) :=
  z.v s*(z.k s*z.G s-b) - (z.F s-z.k s^3/2)^2/2 -
    z.k s^2*z.v s^2/4 - a*z.k s^2/2 + z.k s^6/12

theorem momentum_period : Function.Periodic z.momentum z.period := fun s => by
  simp [momentum,z.pk s,z.pv s,z.pF s,z.pG s]

/-- A differential test for a section with bounded tangential load. -/
theorem momentum_deriv (s) :
    HasDerivAt z.momentum ((z.G s - z.k s*z.v s/2)*z.v s^2) s := by
  have g := (z.dv s).mul (((z.dk s).mul (z.dG s)).sub_const b)
  have h := (((z.dF s).sub (((z.dk s).pow 3).div_const 2)).pow 2).div_const 2
  have i := (((z.dk s).pow 2).mul ((z.dv s).pow 2)).div_const 4
  have j := (((z.dk s).pow 2).const_mul a).div_const 2
  apply ((((g.sub h).sub i).sub j).add (((z.dk s).pow 6).div_const 12)).congr_deriv
  simp only [Pi.pow_apply,Pi.sub_apply,Pi.mul_apply]
  ring

def primitive (K t : ℝ) := z.k t*z.F t + K*(z.k t^3*z.F t+2*b*z.v t)
def load (K t : ℝ) := 3*z.v t + K*(5*z.k t^2*z.v t + 2*b)
def primitiveRate (K t : ℝ) :=
  2*(1+K*z.k t^2)*z.D t+b*z.k t+z.load K t*z.F t

theorem primitive_deriv (K t) :
    HasDerivAt (z.primitive K) (z.primitiveRate K t) t := by
  apply (((z.dk t).mul (z.dF t)).add
    (((((z.dk t).pow 3).mul (z.dF t)).add ((z.dv t).const_mul (2*b))).const_mul K)).congr_deriv
  simp only [primitiveRate,load,D,u,Pi.pow_apply]
  ring

end Orbit

end ClosedSimilarity.Pitch

namespace ClosedSimilarity.Pitch

theorem periodic_sign {f g v : ℝ → ℝ} {L : ℝ}
    (d : ∀ s, HasDerivAt f (g s*v s^2) s) (m : ∀ s, 0 < g s)
    (p : Function.Periodic f L) (l : 0 < L) (s : ℝ) : v s = 0 := by
  have k := monotone_of_hasDerivAt_nonneg d (fun s => mul_nonneg (m s).le (sq_nonneg _))
  have z : IsLocalMax f s := by
    filter_upwards [Iio_mem_nhds (show s < s+L by linarith)] with t h
    exact (k (show t ≤ s+L from le_of_lt h)).trans_eq (p s)
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp (z.hasDerivAt_eq_zero (d s))).resolve_left (m s).ne')

theorem multiplier_zero {f g v : ℝ → ℝ} {L : ℝ}
    (d : ∀ s, HasDerivAt f (g s*v s^2) s) (h : Continuous g)
    (p : Function.Periodic f L) (l : 0 < L) (u : ∃ s, v s ≠ 0) : ∃ t, g t = 0 := by
  obtain ⟨s,k⟩ := u
  have w : ¬∀ t, 0 < g t := fun a => k (periodic_sign d a p l s)
  have y : ¬∀ t, g t < 0 := by
    intro a
    have e (t) : HasDerivAt (-f) ((-g t)*v t^2) t := by rw [neg_mul];exact (d t).neg
    exact k (periodic_sign e (fun t => neg_pos.mpr (a t)) (fun t => by simp [p t]) l s)
  push Not at w y
  obtain ⟨x,i⟩ := w
  obtain ⟨z,j⟩ := y
  obtain ⟨t,_,a⟩ := intermediate_value_uIcc (a:=x) (b:=z) h.continuousOn
    (show 0 ∈ uIcc (g x) (g z) from ⟨min_le_of_left_le i,le_max_of_le_right j⟩)
  exact ⟨t,a⟩

namespace Orbit
variable {a b : ℝ} (z : Orbit a b)

theorem section_point : ∃ t, z.G t = z.k t*z.v t/2 := by
  obtain ⟨t,k⟩ := multiplier_zero (g:=fun s => z.G s-z.k s*z.v s/2)
    (v:=z.v) z.momentum_deriv ((cont z.dG).sub (((cont z.dk).mul (cont z.dv)).div_const 2))
    z.momentum_period z.pos z.moving
  exact ⟨t,sub_eq_zero.mp k⟩

end Orbit

end ClosedSimilarity.Pitch

namespace ClosedSimilarity.Pitch

namespace Orbit
variable {a b : ℝ} {z : Orbit a b}

namespace Normalized
variable (n : z.Normalized)
include n

theorem u_le (s) : z.u s ≤ 1 := by
  have t := n.le s;unfold S at t
  nlinarith [sq_nonneg (z.v s)]

omit n in
theorem u_nn (z : Orbit a b) (s) : 0 ≤ z.u s := by unfold u;positivity

theorem v_le (s) : |z.v s| ≤ 1 := by
  have t := n.le s;unfold S at t
  nlinarith [sq_abs (z.v s),sq_nonneg (z.u s)]

theorem k_le (s) : |z.k s| ≤ 2 := by
  have t := n.u_le s;unfold u at t
  nlinarith [sq_abs (z.k s)]

theorem k2 (s) : z.k s^2 ≤ 2 := by
  have t := n.u_le s;unfold u at t
  linarith

theorem kv (s) : |z.k s*z.v s| ≤ 2 := by
  simpa using product_bound (n.k_le s) (n.v_le s)

theorem marker : ∃ t, |z.G t| ≤ 1 := by
  obtain ⟨s,u⟩ := z.section_point
  refine ⟨s,?_⟩
  rw [u,abs_div,abs_of_pos (two_pos : (0:ℝ)<2)]
  linarith [n.kv s]

theorem window_G (p : 0 ≤ a) :
    ∃ t, ∀ x ∈ Icc t (t+1), |z.G x| ≤ a + 8 := by
  obtain ⟨s,q⟩ := n.marker
  refine ⟨s,fun t h => ?_⟩
  have r := oscillation z.smooth_G h.1 (q:=a+3) (by
    intro x _
    have d := n.le x
    have v : 0 ≤ z.S x := by unfold S;positivity
    rw [abs_le]
    constructor <;> nlinarith [n.u_le x,u_nn z x,sq_nonneg (z.u x)])
  rw [abs_le] at q r ⊢
  have j := abs_le.mp (n.kv s)
  have k := abs_le.mp (n.kv t)
  constructor <;> linarith [mul_le_mul_of_nonneg_left h.2 (by linarith : 0 ≤ a+3)]

theorem find_F (s : ℝ) : ∃ t ∈ Ioo s (s+1/4), |z.F t| ≤ 12 := by
  obtain ⟨t,i,e⟩ := secant z.dv (by linarith : s < s+1/4)
  have k : |z.k t^3| ≤ 2^3 := by rw [←Real.norm_eq_abs,norm_pow,Real.norm_eq_abs];gcongr;exact n.k_le t
  refine ⟨t,i,?_⟩
  rw [abs_le] at k ⊢
  constructor <;> linarith [abs_le.mp (n.v_le s),abs_le.mp (n.v_le (s+1/4))]

end Normalized

end Orbit

end ClosedSimilarity.Pitch

namespace ClosedSimilarity.Pitch

namespace Orbit
variable {a b : ℝ} {z : Orbit a b}

namespace Normalized
variable (n : z.Normalized)
include n

theorem absolute_rotation (p : 0 ≤ a) : |b| ≤ 2*a+64 := by
  obtain ⟨s,g⟩ := n.window_G p
  obtain ⟨x,h,j⟩ := n.find_F s
  obtain ⟨y,k,l⟩ := n.find_F (s+3/4)
  have w : 1/2 < y-x := by linarith [h.2,k.1]
  obtain ⟨t,tv,u⟩ := secant z.dF (show x < y by linarith)
  have c := product_bound (n.k_le t) (g t
    ⟨by linarith [tv.1,h.1],by linarith [tv.2,k.2]⟩)
  have d : |z.k t*z.G t-b| ≤ 48 := by
    have m := (abs_sub _ _).trans (add_le_add l j)
    rw [u,abs_mul,abs_of_pos (by linarith : 0 < y-x)] at m
    nlinarith
  exact (le_trans (show |b| ≤ |z.k t*z.G t| + |z.k t*z.G t-b| by
    simpa only [sub_sub_cancel] using abs_sub (z.k t*z.G t) (z.k t*z.G t-b))
    (by linarith))

omit n in
theorem S_nonneg (s) : 0 ≤ z.S s := by
  unfold S
  positivity

end Normalized

end Orbit

end ClosedSimilarity.Pitch

#print axioms ClosedSimilarity.Pitch.Orbit.dD
#print axioms ClosedSimilarity.Pitch.Orbit.dC
#print axioms ClosedSimilarity.Pitch.Orbit.dR
#print axioms ClosedSimilarity.Pitch.secant
#print axioms ClosedSimilarity.Pitch.Orbit.momentum_deriv
#print axioms ClosedSimilarity.Pitch.Orbit.primitive_deriv
#print axioms ClosedSimilarity.Pitch.Orbit.section_point
#print axioms ClosedSimilarity.Pitch.Orbit.Normalized.marker
#print axioms ClosedSimilarity.Pitch.Orbit.Normalized.window_G
#print axioms ClosedSimilarity.Pitch.Orbit.Normalized.find_F
#print axioms ClosedSimilarity.Pitch.Orbit.Normalized.absolute_rotation
