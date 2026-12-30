import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Scalar estimates for the BV phase argument.  In the cutoff identities
    r is sqrt(v), and c is the cutoff parameter. -/

noncomputable section
namespace FiveQuestions.ZeroPhase

def cost (c r : ℝ) := r / (1 + c*r)
def slope (c r : ℝ) := 1 / (2*r*(1+c*r)^2)
def second (c r : ℝ) := -(1 + 3*c*r) / (4*r^3*(1+c*r)^3)

theorem radial {c r : ℝ} (hc : 0 ≤ c) (hr : 0 < r) :
    r^2*slope c r - cost c r - 2*(r^2)^2*second c r = -c^2*(cost c r)^3 := by
  have hp : 0 < 1+c*r := by positivity
  unfold cost slope second
  field_simp
  ring

theorem angular {c r : ℝ} (hc : 0 ≤ c) (hr : 0 < r) :
    2*r^2*slope c r - cost c r = -c*(cost c r)^2 := by
  have hp : 0 < 1+c*r := by positivity
  unfold cost slope
  field_simp
  ring

theorem capped_branch {c r v : ℝ} (hc : 0 ≤ c) (hr : 0 < r)
    (hv : v ≤ r^2) :
    let l := slope c r
    let b := cost c r - l*r^2
    v*l-(b+l*v) ≤ 0 ∧ 2*v*l-(b+l*v) ≤ 0 := by
  dsimp
  have hl : 0 ≤ slope c r := by unfold slope; positivity
  have ha := angular hc hr
  have hn := mul_nonneg hc (sq_nonneg (cost c r))
  constructor
  · linarith only [hn, ha, mul_nonneg (sq_nonneg r) hl]
  · linarith only [hn, ha, mul_le_mul_of_nonneg_right hv hl]

theorem contact {H a g : ℝ} (ht : g ≤ 1)
    (ha : a^2 ≤ H^2) :
    a^2*g ≤ (a*g)^2 + H^2*(1-g) := by
  have hb := mul_le_mul_of_nonneg_left ht (sq_nonneg a)
  have hu := hb.trans (by simpa using ha : a^2 * 1 ≤ H^2)
  nlinarith only [mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr ht)]

theorem tent {H a b C I : ℝ} (hH : 0 ≤ H)
    (hC : 2*H*I - H^2*(b-a) ≤ C) {loss : ℝ}
    (hI : H*(b-a-loss) ≤ I) :
    H^2*(b-a-loss) ≤ C + H^2*loss := by
  linarith only [hC, mul_le_mul_of_nonneg_left hI hH]

theorem saturation {v delta price test energy : ℝ}
    (hv : 0 < v) (hd : 0 ≤ delta) (hp : price ≤ -v*delta)
    (ht : test ≤ v/4*delta) (he : energy ≤ v/4*delta)
    (minimal : 0 ≤ price + test + energy) :
    delta = 0 := by
  by_contra h
  have hpos := mul_pos hv (lt_of_le_of_ne hd (Ne.symm h))
  linarith only [hpos, hp, ht, he, minimal]

/-- The time derivative of normalized bending is minus the squared force.
    This bound is uniform over all intervals of duration t. -/
theorem bending_decay {m t C J : ℝ}
    (hm : 0 < m) (hJ : t ≤ C^3*J) (hi : J*m ≤ 1)
    (hc : 0 ≤ C) :
    t*m ≤ C^3 := by
  nlinarith only [mul_le_mul_of_nonneg_right hJ hm.le,
    mul_le_mul_of_nonneg_left hi (show 0 ≤ C^3 by positivity)]

/-- If the second term in the cutoff error is substantial, a normalized
    stress peak must be substantial. Here r = epsilon * d^(1/6),
    a = H / d^(1/3), so r^2 a = epsilon^2 H. -/
theorem peak_alternative {r a C z q b : ℝ}
    (ha : 0 ≤ a) (hc : a ≤ C) (hq : 0 ≤ q)
    (hb : 0 < b) (hz : b ≤ z)
    (bound : z ≤ a^2*(q+r)) (small : 2*C^2*q ≤ b) :
    b^2 ≤ 4*C^3*(r^2*a) := by
  have hs := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hc 2) hq
  have h : b ≤ 2*a^2*r := by linarith only [hs, hz, bound, small]
  have ht := pow_le_pow_left₀ hb.le h 2
  have hp := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hc 3)
    (show 0 ≤ r^2*a by positivity)
  nlinarith only [ht, hp]

/-- The two parts of the temporal pairing, after the weighted Cauchy
    inequality in space. D represents the spatial dissipation. -/
theorem time_pair {a D h x y d : ℝ} (ha : 0 ≤ a)
    (hx : x^2 ≤ D) (hy : y^2 ≤ D+h^2) (hd : a*D ≤ d) :
    a*x*y ≤ d + a*h^2/2 := by
  have hxy : 2*x*y ≤ 2*D+h^2 := by nlinarith only [hx, hy, sq_nonneg (x-y)]
  linarith only [hd, mul_le_mul_of_nonneg_left hxy ha]

#print axioms radial
#print axioms angular
#print axioms capped_branch
#print axioms contact
#print axioms tent
#print axioms saturation
#print axioms bending_decay
#print axioms peak_alternative
#print axioms time_pair
end FiveQuestions.ZeroPhase
