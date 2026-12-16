import SolitonClassification.MomentAffine
import SolitonClassification.MomentDrift
import SolitonClassification.MomentCrown

noncomputable section
open Set Filter MvPolynomial
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

namespace Marked

structure Anchored (m : Marked) : Prop where
  scale : m.dil=1
  x : m.curve.x 0=0
  y : m.curve.y 0=0
  tx : m.curve.tx 0=1
  ty : m.curve.ty 0=0
  stationary : m.curve.v 0=0

structure Standard (m : Marked) : Prop extends Anchored m where
  top : m.TopAt 0
  reduced : m.Reduced

variable {m : Marked} {s d : ℝ}

theorem Anchored.drift (h : Anchored m) :
    m.along 0=m.vx ∧ m.across 0=m.vy := by
  simp only [along,across,ax,ay,h.x,h.y,h.tx,h.ty]
  constructor <;> ring

theorem zero_old (s d : ℝ) : old s d 0=s := by simp [old]

theorem scaled_top (hd : 0<d) (h : m.TopAt s) : (m.shift s hd).TopAt 0 := by
  intro t
  have p := pow_pos hd 3
  have k (u) : (m.shift s hd).curve.k u = m.curve.k (old s d u)/d := rfl
  rw [k,k,shift_along,shift_along,shift_across,shift_across,zero_old]
  simp only [div_le_div_iff_of_pos_right hd,div_left_inj' hd.ne',
    div_le_div_iff_of_pos_right p,div_left_inj' p.ne']
  exact h _

theorem scaled_reduced (s : ℝ) (hd : 0<d) (h : m.Reduced) : (m.shift s hd).Reduced := by
  intro c
  have g (t) : m.curve.k t=m.curve.k s := by
    have e : m.curve.k (old s d ((t-s)*d))/d=m.curve.k (old s d 0)/d := c ((t-s)*d)
    rw [zero_old,old,mul_div_cancel_right₀ _ hd.ne',add_sub_cancel] at e
    exact (div_left_inj' hd.ne').mp e
  have z := h (fun t => (g t).trans (g 0).symm)
  exact (show m.rot/d^4=0 by rw [z,zero_div])

theorem anchored_shift (hd : 0<d) (r : d^4=m.dil) (st : m.curve.v s=0) :
    (m.shift s hd).Anchored := by
  constructor
  · exact (show m.dil/d^4=1 by rw [r,div_self m.positive.ne'])
  · simp [shift,change,pointX,zero_old,front]
  · simp [shift,change,pointY,zero_old,side]
  · change m.rayX s d 0=1
    rw [rayX,zero_old,front,←sq,←sq,m.curve.unit]
  · change m.rayY s d 0=0
    rw [rayY,zero_old,side]
    ring
  · change m.curve.v (old s d 0)/d^2=0
    rw [zero_old,st,zero_div]

theorem scale_exists (m : Marked) : ∃ d : ℝ, 0<d ∧ d^4=m.dil := by
  have h := m.positive
  refine ⟨√(√m.dil),by positivity,?_⟩
  rw [show 4=2*2 by rfl,pow_mul,Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt h.le]

theorem standard_shift (hd : 0<d) (r : d^4=m.dil) (a : m.TopAt s) (c : m.Reduced) :
    (m.shift s hd).Standard :=
  ⟨anchored_shift hd r (m.top_stationary a),scaled_top hd a,scaled_reduced s hd c⟩

end Marked

end ClosedSimilarity.ShapeMoments
#print axioms ClosedSimilarity.ShapeMoments.Marked.Anchored.drift
#print axioms ClosedSimilarity.ShapeMoments.Marked.standard_shift
