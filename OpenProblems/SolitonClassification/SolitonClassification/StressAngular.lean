import SolitonClassification.StressRiccati

noncomputable section
open Set Filter Topology
namespace ClosedSimilarity.SlowStress

/-- Coordinates of position and the renormalized stress. The equation is
only imposed away from zero stress. Both the speed and time change may vary. -/
structure AveragedOrbit (a b : ℝ) where
  x : ℝ → ℝ
  y : ℝ → ℝ
  p : ℝ → ℝ
  q : ℝ → ℝ
  cx : Continuous x
  cy : Continuous y
  cp : Continuous p
  cq : Continuous q
  bound : ∀ t, p t ^ 2 + q t ^ 2 ≤ 1
  equation : ∀ t, 0 < p t ^ 2 + q t ^ 2 →
    ∃ l r : ℝ, 0 < l ∧ 1 ≤ r ∧
      HasDerivAt x (l * p t) t ∧ HasDerivAt y (l * q t) t ∧
      HasDerivAt p (-r * (a * x t - b * y t) / 3) t ∧
      HasDerivAt q (-r * (b * x t + a * y t) / 3) t

namespace AveragedOrbit
variable {a b : ℝ} (z : AveragedOrbit a b)

def momentum (t : ℝ) := b*(z.x t*z.q t-z.y t*z.p t)

theorem momentum_square (t : ℝ) :
    z.momentum t ^ 2 ≤ b^2 * (z.x t ^ 2 + z.y t ^ 2) := by
  unfold momentum
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  linarith only [mul_le_mul_of_nonneg_left (z.bound t)
    (show 0≤z.x t ^ 2 + z.y t ^ 2 by positivity),
    sq_nonneg (z.x t*z.p t + z.y t*z.q t)]

theorem momentum_rate {t : ℝ} (h : 0 < z.p t ^ 2 + z.q t ^ 2) :
    ∃ r : ℝ, 1 ≤ r ∧
      HasDerivAt z.momentum (-r*b^2*(z.x t ^ 2 + z.y t ^ 2)/3) t := by
  obtain ⟨l,r,_,hr,dx,dy,dp,dq⟩ := z.equation t h
  refine ⟨r,hr,?_⟩
  apply (((dx.mul dq).sub (dy.mul dp)).const_mul b).congr_deriv
  ring

theorem momentum_zero (t : ℝ) : z.momentum t = 0 := by
  have cm : Continuous z.momentum :=
    continuous_const.mul ((z.cx.mul z.cq).sub (z.cy.mul z.cp))
  apply riccati_zero _ cm _ t
  intro s hn
  have pos : 0 < z.p s ^ 2 + z.q s ^ 2 := by
    by_contra! h
    have p : z.p s=0 := by nlinarith only [h,sq_nonneg (z.q s),sq_nonneg (z.p s)]
    have q : z.q s=0 := by nlinarith only [h,sq_nonneg (z.q s),sq_nonneg (z.p s)]
    exact hn (by simp [momentum,p,q])
  obtain ⟨r,hr,d⟩ := z.momentum_rate pos
  refine ⟨_,d,?_⟩
  linarith only [z.momentum_square s,mul_le_mul_of_nonneg_right hr
    (show 0≤b^2*(z.x s ^ 2 + z.y s ^ 2) by positivity)]

/-- Every nontrivial complete averaged orbit has zero angular coefficient.
No asymptotic conditions at either end, and no lower stress bound. -/
theorem rotation_zero {t : ℝ} (h : 0 < z.p t ^ 2 + z.q t ^ 2) : b = 0 := by
  by_contra hb
  have van (s : ℝ) (hs : 0 < z.p s ^ 2 + z.q s ^ 2) : z.x s = 0 ∧ z.y s = 0 := by
    obtain ⟨r,hr,dm⟩ := z.momentum_rate hs
    have eq : z.momentum=(fun _ => 0) := funext z.momentum_zero
    rw [eq] at dm
    have zero := dm.unique (hasDerivAt_const s (0:ℝ))
    have nz : -r*b^2 ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (by linarith only [hr])) (pow_ne_zero _ hb)
    have side := (mul_eq_zero.mp ((div_eq_zero_iff.mp zero).resolve_right (by norm_num))).resolve_left nz
    constructor <;> nlinarith only [side,sq_nonneg (z.x s),sq_nonneg (z.y s)]
  have near : ∀ᶠ s in 𝓝 t, z.x s = 0 ∧ z.y s = 0 := by
    have c : Continuous (fun s=> z.p s^2+z.q s^2) := (z.cp.pow 2).add (z.cq.pow 2)
    filter_upwards [c.continuousAt.eventually (lt_mem_nhds h)] with s hs
    exact van s hs
  obtain ⟨l,r,hl,_,dx,dy,_,_⟩ := z.equation t h
  have x0 := (dx.congr_of_eventuallyEq (f₁:=fun _=>0) (near.mono fun _ u=>u.1.symm)).unique
    (hasDerivAt_const t (0:ℝ))
  have y0 := (dy.congr_of_eventuallyEq (f₁:=fun _=>0) (near.mono fun _ u=>u.2.symm)).unique
    (hasDerivAt_const t (0:ℝ))
  rw [(mul_eq_zero.mp x0).resolve_left hl.ne',(mul_eq_zero.mp y0).resolve_left hl.ne'] at h
  norm_num at h

end AveragedOrbit
end ClosedSimilarity.SlowStress
#print axioms ClosedSimilarity.SlowStress.AveragedOrbit.rotation_zero
