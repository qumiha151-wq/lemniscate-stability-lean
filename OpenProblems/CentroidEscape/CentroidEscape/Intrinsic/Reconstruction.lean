import CentroidEscape.Intrinsic.Window
import CentroidEscape.HigherRegularity
import CentroidEscape.Intrinsic.TwoPoints

/-! Restore the plane coordinates and normalize the constant term. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace CentroidEscape.Intrinsic
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

section

open Real

/-- If the constant in the reduced equation is d^4, dividing arclength
by d in the argument gives the standard normalized expander. -/
def pose (d : ℝ) (a : FourVec) (t : ℝ) : State :=
  ![horiz a t / d^3,vert a t / d^3,-sin t,cos t,a 0/d,a 1/d^2]

theorem fourth_root {x : ℝ} (l : 0 < x) (u : x < 1) :
    ∃ d : ℝ, 0 < d ∧ d < 1 ∧ d^4 = x := by
  let d := √√x
  have h : d^4 = x := by
    rw [show d^4 = (d^2)^2 by ring]
    unfold d
    rw [sq_sqrt (sqrt_nonneg _),sq_sqrt l.le]
  refine ⟨d,by unfold d; positivity,?_,h⟩
  by_contra! e
  exact (h.trans_lt u).not_ge (one_le_pow₀ e)

theorem pose_deriv {d x : ℝ} (hd : 0 < d) {v : ℝ → FourVec} {q : ℝ → ℝ}
    (hv : HasDerivAt v (vectorField (v x) (d^4)) x)
    (hq : HasDerivAt q (v x 0) x) :
    HasDerivAt (fun s => pose d (v s) (q s)) (d • field (pose d (v x) (q x))) x := by
  have a := hasDerivAt_pi.mp hv
  have f : HasDerivAt (fun s => v s 2) (v x 0*v x 3) x := a 2
  have g : HasDerivAt (fun s => v s 3) (d^4-v x 0*v x 2) x := a 3
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · apply ((((f.mul hq.cos).sub (g.mul hq.sin)).div_const (d^3))).congr_deriv
    change _ = d * -sin (q x)
    field_simp
    ring
  · apply (((f.mul hq.sin).add (g.mul hq.cos)).div_const (d^3)).congr_deriv
    change _ = d * cos (q x)
    field_simp
    ring
  · apply hq.sin.neg.congr_deriv
    change _ = d * (-(v x 0/d)*cos (q x))
    field_simp
  · apply hq.cos.congr_deriv
    change _ = d * (v x 0/d*(-sin (q x)))
    field_simp
  · apply ((a 0).div_const d).congr_deriv
    change v x 1/d = d*(v x 1/d^2)
    field_simp
  · apply ((a 1).div_const (d^2)).congr_deriv
    change (v x 2 - v x 0^3/2)/d^2 = d *
      (-(v x 0/d)^3/2 + horiz (v x) (q x)/d^3*cos (q x) - vert (v x) (q x)/d^3*(-sin (q x)))
    unfold horiz vert
    field_simp
    linear_combination -2 * v x 2 * sin_sq_add_cos_sq (q x)

theorem pose_launch {a : FourVec} (d : ℝ) (hp : a 1 = 0) (hg : a 3 = 0) :
    reverseState (pose d a 0) = pose d a 0 := by
  apply shooting_fixed <;> simp [pose,vert,hp,hg]

theorem pose_stop {a : FourVec} (d : ℝ) (hp : a 1 = 0) (hg : a 3 = 0) :
    reverseState (pose d a π) = pose d a π := by
  apply shooting_fixed <;> simp [pose,vert,hp,hg]

end

section

open Real

def Paths.curve {s : Family} (z : Paths s) (p : Param) (d x : ℝ) : State :=
  pose d (z.u p (x/d)) (z.angle p (x/d))

theorem Paths.curve_deriv {s : Family} (z : Paths s) {p : Param} {d : ℝ}
    (hd : 0 < d) (e : d^4 = coeff s p) (x : ℝ) :
    HasDerivAt (z.curve p d) (field (z.curve p d x)) x := by
  have hv := z.derivative p (x/d)
  rw [←e] at hv
  have r := pose_deriv hd hv (z.angle_deriv p (x/d))
  apply (r.scomp x ((hasDerivAt_id' x).div_const d)).congr_deriv
  rw [smul_smul,div_mul_cancel₀ _ hd.ne',one_smul]
  rfl

theorem normalize_lower {d x : ℝ} (hd : 0 < d) (hu : d < 1) (h : 27/20 ≤ x) :
    27/20 ≤ x/d^3 := by
  rw [le_div_iff₀ (by positivity)]
  exact (mul_le_of_le_one_right (by norm_num) (pow_le_one₀ hd.le hu.le)).trans h

/-- A reflected half arc with two observations of a Cartesian coordinate is enough.
All conditions are geometric or refer to the standard six-variable expander. -/
structure HalfArc (L : ℝ) (v : ℝ → State) : Prop where
  pos : 0 < L
  size : L ≤ 15/2
  equation : ∀ x, HasDerivAt v (field (v x)) x
  left : reverseState (v 0) = v 0
  right : reverseState (v L) = v L
  horizontal : v 0 2 = 0
  vertical : v 0 3 = 1
  speed : ∀ x, |v x 2| ≤ 1
  start : 27/20 ≤ v 0 0
  along : 27/20 ≤ v (35*L/64) 0

theorem HalfArc.positive_mean {L : ℝ} {v : ℝ → State} (h : HalfArc L v) :
    1/60 < (∫ x in (0:ℝ)..L, v x 0)/L :=
  two_point_test (x:=fun x => v x 0) (u:=fun x => v x 2)
    (fun t => hasDerivAt_pi.mp (h.equation t) 0) h.speed h.pos h.size h.start h.along

theorem Paths.half {s : Family} (z : Paths s) (h : Sound s) (g : Aligned s) (r : Samples s) :
    ∃ L v, HalfArc L v := by
  obtain ⟨p,hp,a,b,q⟩ := z.endpoint h g
  obtain ⟨l,u⟩ := h.coeff_range r hp
  obtain ⟨d,hd,hu,e⟩ := fourth_root l u
  obtain ⟨p₀,g₀,q₀⟩ := z.initial r p
  have start : z.curve p d 0 = pose d (z.u p 0) 0 := by rw [curve,zero_div,q₀]
  have stop : z.curve p d (d*terminal) = pose d (z.u p terminal) π := by
    rw [curve,mul_div_cancel_left₀ _ hd.ne',q]
  refine ⟨d*terminal,z.curve p d,?_,?_,z.curve_deriv hd e,?_,?_,?_,?_,?_,?_,?_⟩
  · unfold terminal
    positivity
  · unfold terminal
    linarith only [hu]
  · rw [start]
    exact pose_launch d p₀ g₀
  · rw [stop]
    exact pose_stop d a b
  · rw [start]
    exact neg_eq_zero.mpr sin_zero
  · rw [start]
    exact cos_zero
  · intro x
    change |-sin (z.angle p (x/d))| ≤ 1
    rw [abs_neg]
    exact abs_sin_le_one _
  · rw [start]
    change 27/20 ≤ horiz (z.u p 0) 0 / d^3
    apply normalize_lower hd hu
    simpa only [horiz,cos_zero,sin_zero,mul_one,mul_zero,sub_zero] using z.start_bound h r hp
  · rw [curve,show (35*(d*terminal)/64)/d = 35*terminal/64 by field_simp]
    exact normalize_lower hd hu (z.at_second h r hp)

end

end CentroidEscape.Intrinsic
