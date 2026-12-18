import SolitonClassification.Decay.Track

/-! # Quadratic correctors for the two fast modes. Identities before estimates. -/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
open ClosedSimilarity.Pitch ClosedSimilarity.Radius
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Decay

/-- Quadratic coefficients in the two rotating force projections. -/
structure Quad where
  x : ℝ
  y : ℝ
  z : ℝ
  bx : |x| ≤ 2
  byy : |y| ≤ 2
  bz : |z| ≤ 2

namespace Quad
variable (q : Quad)
def ev (A E : ℝ) := q.x*A^2+q.y*(A*E)+q.z*E^2
def diff (A E a e : ℝ) := q.x*(2*A*a)+q.y*(a*E+A*e)+q.z*(2*E*e)
def radialV : Quad := ⟨-1/3,0,1/3,by norm_num,by norm_num,by norm_num⟩
def radialU : Quad := ⟨0,2,0,by norm_num,by norm_num,by norm_num⟩
variable {w α θ s : ℝ} (z : Track w α θ)
def angularV (z : Track w α θ) : Quad := ⟨-θ/6,-α/2,θ/3,
  by rw [abs_div,abs_neg];norm_num;linarith [z.t_le],
  by rw [abs_div,abs_neg];norm_num;linarith [z.a_le],
  by rw [abs_div];norm_num;linarith [z.t_le]⟩
def angularU (z : Track w α θ) : Quad := ⟨-α,3*θ/2,α/2,
  by rw [abs_neg];linarith [z.a_le],
  by rw [abs_div,abs_mul];norm_num;linarith [z.t_le],
  by rw [abs_div];norm_num;linarith [z.a_le]⟩

def val (s : ℝ) := q.ev (z.A s) (z.E s)
def rate (s : ℝ) := q.diff (z.A s) (z.E s) (z.As s) (z.Es s)
theorem deriv (s : ℝ) : HasDerivAt (q.val z) (w*q.rate z s) s := by
  apply (((((z.dA s).pow 2).const_mul q.x).add
    (((z.dA s).mul (z.dE s)).const_mul q.y)).add
      (((z.dE s).pow 2).const_mul q.z)).congr_deriv
  unfold rate diff
  ring

theorem bounded {X Y Z M : ℝ} (a : |X| ≤ M) (b : |Y| ≤ M) (c : |Z| ≤ M) :
    |q.x*X+q.y*Y+q.z*Z| ≤ 6*M := by
  rw [abs_le]
  constructor <;> linarith [abs_le.mp (product_bound q.bx a),
    abs_le.mp (product_bound q.byy b),abs_le.mp (product_bound q.bz c)]
end Quad

end ClosedSimilarity.Decay

namespace ClosedSimilarity.Decay

namespace Track
variable {w α θ τ s t : ℝ} (z : Track w α θ)

theorem norm_eq (s) : z.A s^2+z.E s^2=z.S s*z.R s := by
  unfold A E R S
  ring

def term (q r : Quad) (s : ℝ) :=
  q.val z s*(z.S s-3*z.u s^2)+r.val z s*(z.u s*z.v s)

/-- Exact removal of the two fast modes of the oscillator in the radial derivative. -/
theorem radial_identity (s) :
    z.term Quad.radialV Quad.radialU s =
      -z.F s^2*z.S s^2+(2*z.A s^2+z.E s^2)*z.S s/3 := by
  unfold term Quad.val Quad.ev
  simp only [Quad.radialV,Quad.radialU,A,E,S]
  ring

/-- Angular momentum uses the weight S^(-1/4). The anisotropic part
is an exact combination of the same two fast modes. -/
theorem angular_identity (s) :
    z.term (Quad.angularV z) (Quad.angularU z) s =
      (α*z.F s*z.G s-θ*z.F s^2+θ*z.R s/3)*z.S s^2-
      (θ*z.A s+α*z.E s)*z.v s*z.F s*z.S s/2 := by
  unfold term Quad.val Quad.ev
  simp only [Quad.angularV,Quad.angularU,A,E,S,R]
  ring

end Track

end ClosedSimilarity.Decay

namespace ClosedSimilarity.Decay

namespace Quad
variable {w α θ : ℝ} (z : Track w α θ) (q : Quad)

theorem val_le (s : ℝ) :
    |q.val z s| ≤ 24*z.h s^4*z.Y s^2 := by
  have i := z.A_le s
  have j := z.E_le s
  apply le_trans (q.bounded (M:=(2*z.h s^2*z.Y s)^2) ?_ ?_ ?_) (by exact le_of_eq (by ring))
  · rw [sq,abs_mul,←sq]; exact pow_le_pow_left₀ (abs_nonneg _) i 2
  · rw [sq]; exact product_bound i j
  rw [sq,abs_mul,←sq]; exact pow_le_pow_left₀ (abs_nonneg _) j 2

theorem rate_le (s : ℝ) :
    |q.rate z s| ≤ 72*z.h s^2*z.Y s^3 := by
  have i := z.A_le s
  have j := z.E_le s
  have a := z.As_le s
  have b := z.Es_le s
  apply le_trans (q.bounded (M:=12*z.h s^2*z.Y s^3) ?_ ?_ ?_) (by exact le_of_eq (by ring))
  · rw [mul_assoc,abs_mul,abs_of_pos (two_pos : (0:ℝ)<2)]
    linarith [product_bound i a]
  · apply (abs_add_le _ _).trans
    linarith [product_bound a j,product_bound i b]
  rw [mul_assoc,abs_mul,abs_of_pos (two_pos : (0:ℝ)<2)]
  linarith [product_bound j b]
end Quad

end ClosedSimilarity.Decay

namespace ClosedSimilarity.Decay

namespace Track
variable {w α θ τ s t : ℝ} (z : Track w α θ)

variable (q r : Quad)
def num (s : ℝ) := q.val z s*z.V s+r.val z s*z.U s
def ns (s : ℝ) :=
  q.rate z s*z.V s+r.rate z s*z.U s+q.val z s*(z.k s*z.F s)
def P (s : ℝ) := z.num q r s / z.h s^8
def Ps (s : ℝ) := (z.ns q r s*z.h s-8*z.num q r s*z.hs s)/z.h s^9
def mode (s : ℝ) := z.term q r s/z.h s^8

theorem dnum (s) :
    HasDerivAt (z.num q r) (z.term q r s+w*z.ns q r s) s := by
  apply (((q.deriv z s).mul (z.dV s)).add ((r.deriv z s).mul (z.dU s))).congr_deriv
  unfold term ns
  ring

theorem dP (p : 0 < z.h s) :
    HasDerivAt (z.P q r) (z.mode q r s+w*z.Ps q r s) s := by
  apply ((z.dnum q r s).div ((z.dh p).pow 8) (pow_ne_zero 8 p.ne')).congr_deriv
  simp only [Ps,mode,Pi.pow_apply]
  field_simp
  ring

theorem num_le (s) :
    |z.num q r s| ≤ 96*z.h s^7*z.Y s^2 := by
  apply (abs_add_le _ _).trans
  linarith [product_bound (q.val_le z s) (z.V_le s), product_bound (r.val_le z s) (z.U_le s)]

theorem ns_le (s) :
    |z.ns q r s| ≤ 336*z.h s^5*z.Y s^3 := by
  apply (abs_add_le _ _).trans
  apply (add_le_add (abs_add_le _ _) (le_refl _)).trans
  linarith [product_bound (q.rate_le z s) (z.V_le s),product_bound (r.rate_le z s) (z.U_le s),
    product_bound (q.val_le z s) (product_bound (z.k_le s) (z.F_le s))]

end Track

end ClosedSimilarity.Decay

namespace ClosedSimilarity.Decay

namespace Track
variable {w α θ τ s t : ℝ} (z : Track w α θ)

variable (q r : Quad)
theorem P_le (p : 0 < z.h s) : |z.P q r s| * z.h s ≤ 96*z.Y s^2 := by
  rw [P,abs_div,abs_of_pos (pow_pos p 8),div_mul_eq_mul_div,div_le_iff₀ (pow_pos p 8)]
  linarith [mul_le_mul_of_nonneg_right (z.num_le q r s) p.le]

theorem Ps_le (p : 0 < z.h s) : |z.Ps q r s| * z.h s^3 ≤ 1200*z.Y s^3 := by
  have e := z.Yp p
  have j : |z.num q r s*z.hs s| ≤ 96*z.h s^6*z.Y s^3 := by
    apply le_of_mul_le_mul_right _ p
    rw [abs_mul,mul_assoc]
    apply (mul_le_mul (z.num_le q r s) (z.hs_le p) (by positivity) (by positivity)).trans
    exact le_of_eq (by ring)
  have u : |z.ns q r s*z.h s-8*z.num q r s*z.hs s| ≤ 1200*z.h s^6*z.Y s^3 := by
    apply (abs_sub _ _).trans
    rw [mul_assoc 8,abs_mul,abs_of_pos p,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<8)]
    linarith [mul_le_mul_of_nonneg_right (z.ns_le q r s) p.le,
      show 0 ≤ z.h s^6*z.Y s^3 by positivity]
  rw [Ps,abs_div,abs_of_pos (pow_pos p 9),div_mul_eq_mul_div,div_le_iff₀ (pow_pos p 9)]
  linarith [mul_le_mul_of_nonneg_right u (pow_pos p 3).le]

end Track

end ClosedSimilarity.Decay

#print axioms ClosedSimilarity.Decay.Quad.deriv
#print axioms ClosedSimilarity.Decay.Quad.bounded
#print axioms ClosedSimilarity.Decay.Track.norm_eq
#print axioms ClosedSimilarity.Decay.Track.radial_identity
#print axioms ClosedSimilarity.Decay.Track.angular_identity
#print axioms ClosedSimilarity.Decay.Quad.val_le
#print axioms ClosedSimilarity.Decay.Quad.rate_le
#print axioms ClosedSimilarity.Decay.Track.dP
#print axioms ClosedSimilarity.Decay.Track.num_le
#print axioms ClosedSimilarity.Decay.Track.ns_le
#print axioms ClosedSimilarity.Decay.Track.P_le
#print axioms ClosedSimilarity.Decay.Track.Ps_le
