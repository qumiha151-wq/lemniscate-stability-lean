import SolitonClassification.Decay.Angular

/-! # Corrected radial projection and its bounded angle. -/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
open ClosedSimilarity.Pitch ClosedSimilarity.Radius
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Decay

namespace Track
variable {w α θ τ s t : ℝ} (z : Track w α θ)

structure Zone (s : ℝ) : Prop where
  hp : 0 < z.h s
  slow : 10^6*w*z.Y s ≤ z.h s^3

structure Scale (z : Track w α θ) (τ : ℝ) : Prop where
  pos : 0 < τ
  small : τ ≤ g α θ
  slow : 10^12*w*Radius.B ≤ τ^3

namespace Scale
variable {z : Track w α θ} (m : z.Scale τ)
include m

theorem one : τ ≤ 1/10^7 := m.small.trans z.gsmall
theorem tiny : 10^12*w ≤ τ^3 := by
  linarith [m.slow,mul_le_mul_of_nonneg_left Radius.B_large z.wp.le,z.wp]
theorem fast : w ≤ τ^2 := by
  have d : τ^3 ≤ τ^2 := by linarith [mul_le_mul_of_nonneg_right m.one (sq_nonneg τ),sq_nonneg τ]
  linarith [m.tiny,z.wp]
theorem zone (l : τ ≤ z.h s) : z.Zone s := by
  have i := m.pos.trans_le l
  exact ⟨i,by linarith [pow_le_pow_left₀ m.pos.le l 3,m.slow,
    mul_le_mul_of_nonneg_left (z.YB s) z.wp.le,mul_pos z.wp (z.Yp i)]⟩
end Scale

namespace Zone
variable {z : Track w α θ} (m : z.Zone s)
include m
theorem yp : 0 < z.Y s := z.Yp m.hp

theorem absorb : 10^6*z.remainder s ≤ z.Y s^2 := by
  rw [remainder,←mul_div_assoc,div_le_iff₀ (pow_pos m.hp 3)]
  linarith [mul_le_mul_of_nonneg_right m.slow (sq_nonneg (z.Y s))]
theorem first : 10^6*w ≤ z.h s^2 := by
  apply le_of_mul_le_mul_right _ m.hp
  linarith [m.slow,mul_le_mul_of_nonneg_left (z.hY s) z.wp.le]
theorem perturbation (q r : Quad) : |w*z.P q r s| ≤ z.h s^2*z.Y s := by
  rw [abs_mul,abs_of_pos z.wp]
  apply le_of_mul_le_mul_right _ m.hp
  linarith [mul_le_mul_of_nonneg_left (z.P_le q r m.hp) z.wp.le,
    mul_le_mul_of_nonneg_right m.slow m.yp.le,mul_nonneg z.wp.le (sq_nonneg (z.Y s))]
end Zone

end Track

end ClosedSimilarity.Decay

namespace ClosedSimilarity.Decay

namespace Track
variable {w α θ τ s t : ℝ} (z : Track w α θ)

def J (s : ℝ) := z.A s-w*z.P Quad.radialV Quad.radialU s
def Js (s : ℝ) := z.As s-z.mode Quad.radialV Quad.radialU s-
  w*z.Ps Quad.radialV Quad.radialU s

theorem dJ (p : 0 < z.h s) :
    HasDerivAt z.J (w*z.Js s) s := by
  apply ((z.dA s).sub ((z.dP Quad.radialV Quad.radialU p).const_mul w)).congr_deriv
  unfold Js
  ring

theorem radial_control (p : 0 < z.h s) :
    z.R s/3 ≤ z.F s^2+z.mode Quad.radialV Quad.radialU s := by
  rw [mode,z.radial_identity,show z.h s^8=z.S s^2 by rw [←z.h4];ring]
  have a : 0 < z.S s := by rw [←z.h4];positivity
  field_simp
  linarith [z.norm_eq s,sq_nonneg (z.A s)]

theorem radial_term (p : 0 < z.h s) :
    -1200*z.remainder s ≤ w*z.Ps Quad.radialV Quad.radialU s := by
  rw [remainder,←mul_div_assoc,div_le_iff₀ (pow_pos p 3)]
  linarith [mul_le_mul_of_nonneg_left (z.Ps_le Quad.radialV Quad.radialU p) z.wp.le,
    mul_le_mul_of_nonneg_right (neg_le_abs (z.Ps Quad.radialV Quad.radialU s))
      (mul_pos z.wp (pow_pos p 3)).le]

namespace Zone
variable {z : Track w α θ} (m : z.Zone s)
include m
theorem J_le : |z.J s| ≤ 3*z.h s^2*z.Y s := by
  apply (abs_sub _ _).trans
  linarith [z.A_le s,m.perturbation Quad.radialV Quad.radialU]
theorem Js_le : z.Js s ≤ 3*z.h s^2-z.Y s^2/4 := by
  have i := (abs_le.mp (product_bound z.a_le (z.u_le s))).2
  have j := (abs_le.mp (product_bound z.t_le (z.v_le s))).2
  unfold Js As
  linarith [z.radial_control m.hp,z.radial_term m.hp,m.absorb,z.Y2 s,z.Rnn s,sq_nonneg (z.h s)]
end Zone

end Track

end ClosedSimilarity.Decay

namespace ClosedSimilarity.Decay

namespace Track
variable {w α θ τ s t : ℝ} (z : Track w α θ)

def angle (τ s : ℝ) := Real.arctan (z.J s/(τ^2*z.Y s))
def den (τ s : ℝ) := τ^4*z.Y s^2+z.J s^2
def swing (s : ℝ) := z.Y s*z.Js s-z.J s*z.Ys s
def angularRate (τ s : ℝ) := τ^2*z.swing s/z.den τ s

theorem dangle (q : 0 < τ) (p : 0 < z.h s) :
    HasDerivAt (z.angle τ) (w*z.angularRate τ s) s := by
  have y := z.Yp p
  apply (((z.dJ p).div ((z.dY p).const_mul (τ^2))
    (show τ^2*z.Y s≠0 by positivity)).arctan).congr_deriv
  simp only [Pi.div_apply,angularRate,swing,den]
  field_simp
theorem angle_le (τ s) : |z.angle τ s| ≤ 2 := by
  rw [angle,abs_le]
  constructor <;> linarith [Real.pi_lt_four,Real.arctan_lt_pi_div_two (z.J s/(τ^2*z.Y s)),
    Real.neg_pi_div_two_lt_arctan (z.J s/(τ^2*z.Y s))]

theorem den_pos (q : 0 < τ) (p : 0 < z.h s) : 0 < z.den τ s := by
  unfold den
  have := z.Yp p
  positivity

end Track

end ClosedSimilarity.Decay

namespace ClosedSimilarity.Decay

namespace Track
variable {w α θ τ s t : ℝ} (z : Track w α θ)

namespace Zone
variable {z : Track w α θ} (m : z.Zone s)
include m

theorem away (c : 100*z.h s ≤ z.Y s) : z.swing s ≤ -z.Y s^3/8 := by
  have t : 10^4*z.h s^2 ≤ z.Y s^2 := by
    linarith [pow_le_pow_left₀ (mul_nonneg (by norm_num) m.hp.le) c 2]
  unfold swing
  linarith [mul_le_mul_of_nonneg_right t m.yp.le,mul_le_mul_of_nonneg_left m.Js_le m.yp.le,
    (abs_le.mp (product_bound m.J_le (z.Ys_le m.hp))).1,pow_pos m.yp 3]

theorem den_le (q : 0 < τ) (e : τ ≤ z.h s) :
    z.den τ s ≤ 10*z.h s^4*z.Y s^2 := by
  have u := pow_le_pow_left₀ (abs_nonneg _) m.J_le 2
  rw [sq_abs] at u
  unfold den
  linarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ q.le e 4) (sq_nonneg (z.Y s))]

theorem drop (q : 0 < τ) (e : τ ≤ z.h s) (c : 100*z.h s ≤ z.Y s) :
    z.angularRate τ s*z.h s^4 ≤ -(τ^2*z.Y s)/80 := by
  rw [angularRate,div_mul_eq_mul_div,div_le_iff₀ (z.den_pos q m.hp)]
  linarith [mul_le_mul_of_nonneg_left (m.away c)
      (mul_nonneg (sq_nonneg τ) (pow_pos m.hp 4).le),
    mul_le_mul_of_nonneg_left (m.den_le q e) (mul_nonneg (sq_nonneg τ) m.yp.le)]
end Zone

end Track

end ClosedSimilarity.Decay

#print axioms ClosedSimilarity.Decay.Track.Scale.zone
#print axioms ClosedSimilarity.Decay.Track.Zone.absorb
#print axioms ClosedSimilarity.Decay.Track.Zone.perturbation
#print axioms ClosedSimilarity.Decay.Track.dJ
#print axioms ClosedSimilarity.Decay.Track.Zone.Js_le
#print axioms ClosedSimilarity.Decay.Track.dangle
#print axioms ClosedSimilarity.Decay.Track.angle_le
#print axioms ClosedSimilarity.Decay.Track.Zone.drop
