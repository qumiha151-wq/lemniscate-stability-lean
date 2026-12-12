import LengthGrowth.ActualFlow.RotatingFrame

noncomputable section
open Set
namespace LengthGrowth.RotatingFront.Frame.Turning

/-- Match two primitives on a signed interval based at zero. -/
theorem signed_primitive {f g h : ℝ → ℝ} {b : ℝ} (start : f 0 = g 0)
    (df : ∀ x ∈ uIcc 0 b, HasDerivAt f (h x) x)
    (dg : ∀ x ∈ uIcc 0 b, HasDerivAt g (h x) x)
    {s : ℝ} (hs : s ∈ uIcc 0 b) : f s = g s := by
  rcases le_total 0 b with hb|hb
  · rw [uIcc_of_le hb] at df dg hs
    exact same_primitive start df dg hs
  rw [uIcc_of_ge hb] at df dg hs
  have d (x : ℝ) (hx : x ∈ Icc s 0) : HasDerivAt (fun z => f z-g z) 0 x := by
    have hr : x ∈ Icc b 0 := ⟨hs.1.trans hx.1, hx.2⟩
    exact ((df x hr).sub (dg x hr)).congr_deriv (sub_self _)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f := fun z => f z-g z) (f' := fun _ => (0:ℝ)) hs.2
    (fun x hx => (d x hx).continuousAt.continuousWithinAt)
    (fun x hx => d x (Ioo_subset_Icc_self hx)) (continuous_const.intervalIntegrable ..)
  symm
  apply sub_eq_zero.mp
  simpa [start] using e.symm

/-- One side of the normalized arc, with either sign of b. The angle and
position variations at the center can be nonzero. The force notation makes
the scalar equation k_t = -F_ss-k^2 F+k/2+G k_s explicit. -/
structure Side where
  b : ℝ
  k : ℝ → ℝ
  p : ℝ → ℝ
  F : ℝ → ℝ
  Fs : ℝ → ℝ
  Fss : ℝ → ℝ
  G : ℝ → ℝ
  θ : ℝ → ℝ
  x : ℝ → ℝ
  y : ℝ → ℝ
  α : ℝ → ℝ
  u : ℝ → ℝ
  v : ℝ → ℝ
  dk : ∀ r ∈ uIcc 0 b, HasDerivAt k (p r) r
  dF : ∀ r ∈ uIcc 0 b, HasDerivAt F (Fs r) r
  dFs : ∀ r ∈ uIcc 0 b, HasDerivAt Fs (Fss r) r
  dG : ∀ r ∈ uIcc 0 b, HasDerivAt G (1/2-k r*F r) r
  dθ : ∀ r ∈ uIcc 0 b, HasDerivAt θ (k r) r
  dx : ∀ r ∈ uIcc 0 b, HasDerivAt x (Real.cos (θ r)) r
  dy : ∀ r ∈ uIcc 0 b, HasDerivAt y (Real.sin (θ r)) r
  dα : ∀ r ∈ uIcc 0 b,
    HasDerivAt α (-Fss r-k r^2*F r+k r/2+G r*p r) r
  du : ∀ r ∈ uIcc 0 b, HasDerivAt u (-Real.sin (θ r)*α r) r
  dv : ∀ r ∈ uIcc 0 b, HasDerivAt v (Real.cos (θ r)*α r) r
  G0 : G 0 = 0
  α0 : α 0 = -Fs 0
  u0 : u 0 = F 0*Real.sin (θ 0)-x 0/2
  v0 : v 0 = -F 0*Real.cos (θ 0)-y 0/2
  Fsb : Fs b = 0

namespace Side

variable (a : Side)

def angleSpeed (s : ℝ) := -a.Fs s + a.k s*a.G s
def speedX (s : ℝ) := a.F s*Real.sin (a.θ s)+a.G s*Real.cos (a.θ s)-a.x s/2
def speedY (s : ℝ) := -a.F s*Real.cos (a.θ s)+a.G s*Real.sin (a.θ s)-a.y s/2

theorem reconstruct {s : ℝ} (hs : s ∈ uIcc 0 a.b) :
    a.α s = a.angleSpeed s ∧ a.u s = a.speedX s ∧ a.v s = a.speedY s := by
  have ha (z : ℝ) (hz : z ∈ uIcc 0 a.b) : a.α z = a.angleSpeed z := by
    apply signed_primitive (by simp [angleSpeed,a.α0,a.G0]) a.dα _ hz
    intro x hx
    apply ((a.dFs x hx).neg.add ((a.dk x hx).mul (a.dG x hx))).congr_deriv
    ring
  refine ⟨ha s hs, ?_, ?_⟩
  · apply signed_primitive (by simp [speedX,a.u0,a.G0]) a.du _ hs
    intro x hx
    rw [ha x hx]
    apply ((((a.dF x hx).mul (a.dθ x hx).sin).add
      ((a.dG x hx).mul (a.dθ x hx).cos)).sub ((a.dx x hx).div_const 2)).congr_deriv
    unfold angleSpeed
    ring
  · apply signed_primitive (by simp [speedY,a.v0,a.G0]) a.dv _ hs
    intro x hx
    rw [ha x hx]
    apply ((((a.dF x hx).neg.mul (a.dθ x hx).cos).add
      ((a.dG x hx).mul (a.dθ x hx).sin)).sub ((a.dy x hx).div_const 2)).congr_deriv
    simp only [Pi.neg_apply]
    unfold angleSpeed
    ring

/-- The endpoint is moving with signed speed -G(b). -/
theorem end_rates :
    a.α a.b + (-a.G a.b)*a.k a.b = 0 ∧
    a.u a.b + (-a.G a.b)*Real.cos (a.θ a.b) =
      a.F a.b*Real.sin (a.θ a.b)-a.x a.b/2 ∧
    a.v a.b + (-a.G a.b)*Real.sin (a.θ a.b) =
      -a.F a.b*Real.cos (a.θ a.b)-a.y a.b/2 := by
  obtain ⟨ha,hx,hy⟩ := a.reconstruct (s := a.b) (right_mem_uIcc)
  rw [ha,hx,hy]
  unfold angleSpeed speedX speedY
  rw [a.Fsb]
  constructor
  · ring
  constructor <;> ring

end Side

/-- Only a continuous trace is needed at the initial time. -/
theorem fixed_from_initial {f : ℝ → ℝ} (hf : ContinuousAt f 0)
    (df : ∀ t, 0 < t → HasDerivAt f 0 t) {t : ℝ} (ht : 0 ≤ t) : f t = f 0 := by
  have hc : ContinuousOn f (Icc 0 t) := by
    intro x hx
    rcases hx.1.eq_or_lt with h|h
    · exact h ▸ hf.continuousWithinAt
    exact (df x h).continuousAt.continuousWithinAt
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f := f) (f' := fun _ => (0:ℝ)) ht hc
    (fun x hx => df x hx.1) (continuous_const.intervalIntegrable ..)
  apply sub_eq_zero.mp
  simpa using e.symm

def dot (θ x y : ℝ) := x*Real.cos θ+y*Real.sin θ
def axis (θ q : ℝ) := {z : ℝ × ℝ | dot θ z.1 z.2 = q}

structure Endpoint where
  θ : ℝ → ℝ
  x : ℝ → ℝ
  y : ℝ → ℝ
  F : ℝ → ℝ
  cθ : ContinuousAt θ 0
  cx : ContinuousAt x 0
  cy : ContinuousAt y 0
  dθ : ∀ t, 0 < t → HasDerivAt θ 0 t
  dx : ∀ t, 0 < t → HasDerivAt x (F t*Real.sin (θ t)-x t/2) t
  dy : ∀ t, 0 < t → HasDerivAt y (-F t*Real.cos (θ t)-y t/2) t

namespace Endpoint
variable (e : Endpoint)

def q (t : ℝ) := dot (e.θ t) (e.x t) (e.y t)
def physical (t : ℝ) : ℝ × ℝ := (Real.exp (t/2)*e.x t, Real.exp (t/2)*e.y t)
def line (t : ℝ) := axis (e.θ t) (Real.exp (t/2)*e.q t)

theorem angle_fixed {t : ℝ} (ht : 0 ≤ t) : e.θ t = e.θ 0 :=
  fixed_from_initial e.cθ e.dθ ht

theorem offset_fixed {t : ℝ} (ht : 0 ≤ t) : Real.exp (t/2)*e.q t = e.q 0 := by
  let Q (z : ℝ) := Real.exp (z/2)*e.q z
  have hc : ContinuousAt Q 0 :=
    (Real.continuous_exp.continuousAt.comp (continuousAt_id.div_const 2)).mul
      ((e.cx.mul (Real.continuous_cos.continuousAt.comp e.cθ)).add
        (e.cy.mul (Real.continuous_sin.continuousAt.comp e.cθ)))
  have hd (z : ℝ) (hz : 0 < z) : HasDerivAt Q 0 z := by
    apply ((((hasDerivAt_id' z).div_const 2).exp).mul
       (((e.dx z hz).mul (e.dθ z hz).cos).add ((e.dy z hz).mul (e.dθ z hz).sin))).congr_deriv
    simp only [Pi.add_apply,Pi.mul_apply]
    ring
  simpa [Q] using fixed_from_initial hc hd ht

theorem lies_on (t : ℝ) : e.physical t ∈ e.line t := by
  change dot (e.θ t) (Real.exp (t/2)*e.x t) (Real.exp (t/2)*e.y t) = _
  unfold q dot
  ring

theorem fixed_line {t : ℝ} (ht : 0 ≤ t) : e.line t = axis (e.θ 0) (e.q 0) := by
  unfold line
  rw [e.angle_fixed ht,e.offset_fixed ht]

end Endpoint

theorem dot_shift (n : ℤ) (θ x y : ℝ) :
    dot (θ+n*Real.pi) x y = Real.cos (n*Real.pi)*dot θ x y := by
  unfold dot
  rw [Real.cos_add,Real.sin_add,Real.sin_int_mul_pi]
  ring

theorem common_axis (a b : Endpoint) (n : ℤ)
    (turn : b.θ 0-a.θ 0 = n*Real.pi)
    (position : b.q 0 = Real.cos (n*Real.pi)*a.q 0)
    {t : ℝ} (ht : 0 ≤ t) :
    a.physical t ∈ axis (a.θ 0) (a.q 0) ∧ b.physical t ∈ axis (a.θ 0) (a.q 0) ∧
      a.line t = b.line t ∧ b.line t = axis (a.θ 0) (a.q 0) := by
  have hw : b.θ 0 = a.θ 0 + n*Real.pi := by linarith
  have hc : Real.cos (n*Real.pi) ≠ 0 := by
    have h := Real.sin_sq_add_cos_sq (n*Real.pi)
    rw [Real.sin_int_mul_pi] at h
    intro he
    rw [he] at h
    norm_num at h
  have he : b.line t = axis (a.θ 0) (a.q 0) := by
    rw [b.fixed_line ht,hw,position]
    ext z
    change dot _ _ _ = _ ↔ dot _ _ _ = _
    rw [dot_shift]
    exact mul_right_inj' hc
  refine ⟨?_,?_,(a.fixed_line ht).trans he.symm,he⟩
  · rw [← a.fixed_line ht]
    exact a.lies_on t
  · rw [← he]
    exact b.lies_on t

/-- Reflect in the affine line normal to the unit vector at angle θ. -/
def reflect (θ q : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1-2*(dot θ z.1 z.2-q)*Real.cos θ, z.2-2*(dot θ z.1 z.2-q)*Real.sin θ)

theorem reflect_join {θ q : ℝ} {z : ℝ × ℝ} (hz : z ∈ axis θ q) :
    reflect θ q z = z := by
  change dot θ z.1 z.2 = q at hz
  simp [reflect,hz]

/-- The reflected reverse tangent has angle 2θ-φ,
with θ the angle of the normal to the reflecting line. -/
theorem reverse_tangent (θ φ : ℝ) :
    reflect θ 0 (-Real.cos φ,-Real.sin φ) =
        (Real.cos (2*θ-φ),Real.sin (2*θ-φ)) := by
  simp only [reflect,dot,Real.cos_sub,Real.sin_sub,Real.cos_two_mul,Real.sin_two_mul]
  ext
  · ring
  · linear_combination 2 * Real.sin φ * Real.sin_sq_add_cos_sq θ

theorem integer_turn (a b : Endpoint) (n : ℤ)
    (turn : b.θ 0-a.θ 0 = n*Real.pi) {t : ℝ} (ht : 0 ≤ t) :
    (2*b.θ t-a.θ t)-a.θ t = 2*n*Real.pi := by
  rw [b.angle_fixed ht,a.angle_fixed ht]
  linarith

end LengthGrowth.RotatingFront.Frame.Turning
#print axioms LengthGrowth.RotatingFront.Frame.Turning.Side.reconstruct
#print axioms LengthGrowth.RotatingFront.Frame.Turning.Side.end_rates
#print axioms LengthGrowth.RotatingFront.Frame.Turning.common_axis
#print axioms LengthGrowth.RotatingFront.Frame.Turning.reverse_tangent
#print axioms LengthGrowth.RotatingFront.Frame.Turning.integer_turn
