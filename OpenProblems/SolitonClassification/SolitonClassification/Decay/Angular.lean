import SolitonClassification.Decay.Primitives

/-! # Angular derivative with a strictly signed radial contribution. -/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
open ClosedSimilarity.Pitch ClosedSimilarity.Radius
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Decay

namespace Track
variable {w α θ τ s t : ℝ} (z : Track w α θ)

def L (s : ℝ) := θ*z.D s+α*z.C s
def M (s : ℝ) := z.P (Quad.angularV z) (Quad.angularU z) s
def Ms (s : ℝ) := z.Ps (Quad.angularV z) (Quad.angularU z) s
def err (s : ℝ) :=
  ((θ^2+α^2)*z.k s+z.M s)*z.hs s/z.h s-z.Ms s
def angular (s : ℝ) := (z.L s-w*z.M s)/z.h s
def slope (s : ℝ) := -θ*z.R s/3+w*z.err s

theorem dL (s) : HasDerivAt z.L (w*(α*z.F s*z.G s-θ*z.F s^2)) s := by
  apply (((z.dD s).const_mul θ).add ((z.dC s).const_mul α)).congr_deriv
  ring

theorem mode_angular (p : 0 < z.h s) :
    z.mode (Quad.angularV z) (Quad.angularU z) s =
      (α*z.F s*z.G s-θ*z.F s^2+θ*z.R s/3)-
      (θ*z.A s+α*z.E s)*z.hs s/z.h s := by
  rw [mode,z.angular_identity,←z.h4]
  unfold hs
  field_simp

theorem dangular (p : 0 < z.h s) :
    HasDerivAt z.angular (w*z.slope s/z.h s) s := by
  have m : HasDerivAt z.M
      (z.mode (Quad.angularV z) (Quad.angularU z) s+w*z.Ms s) s := z.dP _ _ p
  apply (((z.dL s).sub (m.const_mul w)).div (z.dh p) p.ne').congr_deriv
  rw [z.mode_angular p]
  simp only [slope,err,L,D,C,Pi.sub_apply]
  field_simp
  ring

end Track

end ClosedSimilarity.Decay

namespace ClosedSimilarity.Decay

namespace Track
variable {w α θ τ s t : ℝ} (z : Track w α θ)

theorem hh (s : ℝ) : z.h s^2 ≤ z.Y s^2 := by linarith [z.Y2 s,z.Rnn s]
include z in
theorem sum_sq : |θ^2+α^2| ≤ 1 := by
  rw [abs_of_nonneg (by positivity)]
  nlinarith [z.sum,z.ap,z.tp,sq_nonneg (θ+α-1),mul_pos z.tp z.ap,
    congrArg (· ^2) z.sum]

theorem M_le (p : 0 < z.h s) : |z.M s| * z.h s ≤ 96*z.Y s^2 := z.P_le _ _ p

theorem err_le (p : 0 < z.h s) : |z.err s| * z.h s^3 ≤ 1300*z.Y s^3 := by
  have e := z.Yp p
  have j : |(θ^2+α^2)*z.k s+z.M s| * z.h s ≤ 98*z.Y s^2 := by
    apply (mul_le_mul_of_nonneg_right (abs_add_le _ _) p.le).trans
    linarith [mul_le_mul_of_nonneg_right (product_bound z.sum_sq (z.k_le s)) p.le,
      z.M_le p,z.hh s]
  have k : |((θ^2+α^2)*z.k s+z.M s)*z.hs s/z.h s| * z.h s^3 ≤ 98*z.Y s^3 := by
    rw [abs_div,abs_of_pos p,abs_mul,div_mul_eq_mul_div,div_le_iff₀ p]
    have b := mul_le_mul j (z.hs_le p) (by positivity) (by positivity)
    linarith [mul_le_mul_of_nonneg_right b p.le]
  apply (mul_le_mul_of_nonneg_right (abs_sub _ _) (pow_pos p 3).le).trans
  have m : |z.Ms s| * z.h s^3 ≤ 1200*z.Y s^3 := z.Ps_le _ _ p
  linarith [pow_pos e 3]

end Track

end ClosedSimilarity.Decay

namespace ClosedSimilarity.Decay

namespace Track
variable {w α θ τ s t : ℝ} (z : Track w α θ)

/-- A second current supplies a strict sign even where both force
coordinates are small. -/
def Q (s : ℝ) := (z.D s+w*α*z.V s/(3*z.h s^2))/z.h s

def Qerr (s : ℝ) := α*z.k s*z.F s/(3*z.h s^2)+
  θ*z.k s*z.hs s/z.h s-α*z.V s*z.hs s/z.h s^3

def Qs (s : ℝ) := α*z.u s-z.F s^2+α*(z.S s-3*z.u s^2)/(3*z.h s^2)-
  z.A s*z.hs s/z.h s+w*z.Qerr s

theorem dQ (p : 0 < z.h s) :
    HasDerivAt z.Q (w*z.Qs s/z.h s) s := by
  have v := ((z.dV s).const_mul (w*α)).div (((z.dh p).pow 2).const_mul 3)
    (show (3:ℝ)*(z.h^2) s ≠ 0 by rw [Pi.pow_apply];positivity)
  apply (((z.dD s).add v).div (z.dh p) p.ne').congr_deriv
  simp only [Qs,Qerr,D,Pi.div_apply,Pi.add_apply,Pi.pow_apply]
  field_simp
  ring

theorem Ahs_le (p : 0 < z.h s) :
    z.A s*z.hs s/z.h s ≤ z.R s/2 := by
  have l : (z.v s*z.F s)^2 ≤ z.S s*z.R s := by
    rw [mul_pow]
    exact mul_le_mul (le_add_of_nonneg_left (sq_nonneg _))
      (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _) (z.Snn s)
  have i : z.A s*(z.v s*z.F s) ≤ z.S s*z.R s := by
    nlinarith [z.norm_eq s,sq_nonneg (z.A s-z.v s*z.F s),sq_nonneg (z.E s)]
  rw [←z.h4] at i
  unfold hs
  field_simp
  linarith

end Track

end ClosedSimilarity.Decay

namespace ClosedSimilarity.Decay

namespace Track
variable {w α θ τ s t : ℝ} (z : Track w α θ)

theorem Qerr_le (p : 0 < z.h s) : |z.Qerr s| * z.h s^3 ≤ 5*z.Y s^3 := by
  have g := z.Yp p
  have r : z.Qerr s*z.h s^3 =
      α*z.k s*z.F s*z.h s/3+(θ*z.k s*z.h s^2-α*z.V s)*z.hs s := by
    unfold Qerr
    field_simp
    ring
  have j : |θ*z.k s*z.h s^2-α*z.V s| ≤ 4*z.h s^3 := by
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_nonneg (sq_nonneg (z.h s))]
    linarith [mul_le_mul_of_nonneg_right (product_bound z.t_le (z.k_le s)) (sq_nonneg (z.h s)),
      product_bound z.a_le (z.V_le s)]
  have l := product_bound (product_bound z.a_le (z.k_le s)) (z.F_le s)
  have e : |(θ*z.k s*z.h s^2-α*z.V s)*z.hs s| ≤ 4*z.h s^2*z.Y s := by
    rw [abs_mul]
    apply (mul_le_mul_of_nonneg_right j (abs_nonneg _)).trans
    linarith [mul_le_mul_of_nonneg_right (z.hs_le p) (sq_nonneg (z.h s))]
  rw [←abs_of_pos (pow_pos p 3),←abs_mul,r]
  apply (abs_add_le _ _).trans
  rw [abs_div,abs_mul,abs_of_pos p,abs_of_pos (by norm_num : (0:ℝ)<3)]
  linarith [mul_le_mul_of_nonneg_right l p.le,
    mul_le_mul_of_nonneg_right (z.hh s) g.le,pow_pos g 3]

theorem Qs_ge (p : 0 < z.h s) :
    α*z.h s^2/3-2*z.R s-5*w*z.Y s^3/z.h s^3 ≤ z.Qs s := by
  have i : z.u s^2 ≤ z.u s*z.h s^2 := by
    have j : 0 ≤ z.u s := by unfold u;positivity
    nlinarith [(abs_le.mp (z.u_le s)).2]
  have j : α*z.h s^2/3 ≤ α*z.u s+α*(z.S s-3*z.u s^2)/(3*z.h s^2) := by
    rw [←z.h4]
    field_simp
    linarith [mul_le_mul_of_nonneg_left i z.ap.le]
  have l : -5*w*z.Y s^3/z.h s^3 ≤ w*z.Qerr s := by
    rw [div_le_iff₀ (pow_pos p 3)]
    have e := z.Qerr_le p
    linarith [mul_le_mul_of_nonneg_left e z.wp.le,
      mul_le_mul_of_nonneg_right (neg_le_abs (z.Qerr s)) (mul_pos z.wp (pow_pos p 3)).le]
  have d : z.F s^2 ≤ z.R s := le_add_of_nonneg_right (sq_nonneg _)
  rw [neg_mul,neg_mul,neg_div] at l
  unfold Qs
  linarith [z.Ahs_le p,z.Rnn s]

end Track

end ClosedSimilarity.Decay

namespace ClosedSimilarity.Decay

namespace Track
variable {w α θ τ s t : ℝ} (z : Track w α θ)

def g (α θ : ℝ) := θ*α/10^7
def W (s : ℝ) := z.angular s-θ/100*z.Q s
def Ws (s : ℝ) := z.slope s-θ/100*z.Qs s
def remainder (s : ℝ) := w*z.Y s^3/z.h s^3

include z in
theorem gp : 0 < g α θ := by unfold g;have := z.ap;have := z.tp;positivity
include z in
theorem gsmall : g α θ ≤ 1/10^7 := by
  unfold g
  linarith [z.tp1,mul_le_of_le_one_right z.tp.le z.ap1]

theorem dW (p : 0 < z.h s) : HasDerivAt z.W (w*z.Ws s/z.h s) s := by
  apply ((z.dangular p).sub ((z.dQ p).const_mul (θ/100))).congr_deriv
  unfold Ws
  ring

theorem rem_pos (p : 0 < z.h s) : 0 < z.remainder s :=
  div_pos (mul_pos z.wp (pow_pos (z.Yp p) 3)) (pow_pos p 3)
theorem err_bound (p : 0 < z.h s) : w*z.err s ≤ 1300*z.remainder s := by
  rw [remainder,←mul_div_assoc,le_div_iff₀ (pow_pos p 3)]
  have j := mul_le_mul_of_nonneg_left (z.err_le p) z.wp.le
  linarith [mul_le_mul_of_nonneg_right (le_abs_self (z.err s)) (mul_pos z.wp (pow_pos p 3)).le]

theorem negative (s) : -θ*z.R s/3-θ/100*(α*z.h s^2/3-2*z.R s) ≤
    -10000*g α θ*z.Y s^2 := by
  rw [g,z.Y2]
  linarith [mul_le_mul_of_nonneg_right z.ap1 (mul_nonneg z.tp.le (z.Rnn s)),
    mul_nonneg z.tp.le (z.Rnn s),mul_nonneg (mul_pos z.tp z.ap).le (sq_nonneg (z.h s))]

theorem Ws_bound (p : 0 < z.h s) :
    z.Ws s ≤ -10000*g α θ*z.Y s^2+1500*z.remainder s := by
  have q : α*z.h s^2/3-2*z.R s-5*z.remainder s ≤ z.Qs s := by
    unfold remainder
    rw [←mul_div_assoc,←mul_assoc]
    exact z.Qs_ge p
  have n := z.negative s
  unfold Ws slope
  linarith [mul_le_mul_of_nonneg_left q z.tp.le,z.err_bound p,z.rem_pos p,
    mul_le_of_le_one_left (z.rem_pos p).le z.tp1]

end Track

end ClosedSimilarity.Decay

#print axioms ClosedSimilarity.Decay.Track.dL
#print axioms ClosedSimilarity.Decay.Track.mode_angular
#print axioms ClosedSimilarity.Decay.Track.dangular
#print axioms ClosedSimilarity.Decay.Track.err_le
#print axioms ClosedSimilarity.Decay.Track.dQ
#print axioms ClosedSimilarity.Decay.Track.Ahs_le
#print axioms ClosedSimilarity.Decay.Track.Qerr_le
#print axioms ClosedSimilarity.Decay.Track.Qs_ge
#print axioms ClosedSimilarity.Decay.Track.dW
#print axioms ClosedSimilarity.Decay.Track.Ws_bound
