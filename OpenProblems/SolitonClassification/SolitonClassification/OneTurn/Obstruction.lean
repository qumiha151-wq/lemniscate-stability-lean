import SolitonClassification.OneTurn.Weighted

/-! # An affine obstruction to a non-dissipating one-turn slice -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open ClosedSimilarity.Turning
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.OneTurn


open Minimum
variable {d D t u z Y Q L α r s x H U c : ℝ} {k v A θ : ℝ → ℝ}

def bonus (D L α : ℝ) := (4/27)*(L*R D-α)
def offset (D r s : ℝ) := D^2*(4*r-(1+1.002*s^2)/(2*s))
def uCost (D r : ℝ) := D^2*(1+2*r^2)
def yGain (D L α r s x : ℝ) :=
  D^2*(L-9*D^2/α-4*r-L^2/(2*s))+3*bonus D L α*x^2
def zCost (D L α r s x : ℝ) := D^2*(2*r^2+L/s)+2*bonus D L α*x^3

theorem affine_algebra (dn : 0 ≤ d) (q : 0 ≤ Q) (y : 0 ≤ Y)
    (h : d ≤ D) (hl : 0 ≤ L) (ha : 0 < α)
    (r₁ : 0 ≤ bonus D L α)
    (f : 4*r*(1-Y)-2*r^2*(u+z)-u-9*d^2/α*Y+L*Y+(L*R d-α)*Q ≤
      (1+2*L*z+L^2*Y+1.002*s^2)/(2*s))
    (a : 4*(3*x^2*Y-2*x^3*z) ≤ 27*d^2*Q) :
    offset D r s-uCost D r*u+yGain D L α r s x*Y-zCost D L α r s x*z ≤ 0 := by
  have e := pow_le_pow_left₀ dn h 2
  have h1 := mul_le_mul_of_nonneg_left e (show 0 ≤ 9/α*Y by positivity)
  have h2 := mul_le_mul_of_nonneg_left e (show 0 ≤ 18*L*Q by positivity)
  have h3 := mul_le_mul_of_nonneg_right e (show 0 ≤ 27*Q by positivity)
  have r₂ : 0 ≤ L*R D-α := by unfold bonus at r₁;linarith only [r₁]
  have i : 4*r*(1-Y)-2*r^2*(u+z)-u-9*D^2/α*Y+L*Y+(L*R D-α)*Q ≤
      (1+2*L*z+L^2*Y+1.002*s^2)/(2*s) := by
    unfold R at f ⊢
    simp only [div_eq_mul_inv] at f h1 ⊢
    linarith only [f,h1,h2]
  have j : 4*(3*x^2*Y-2*x^3*z) ≤ 27*D^2*Q := by linarith only [a,h3]
  have g := mul_le_mul_of_nonneg_left i (sq_nonneg D)
  have b := mul_le_mul_of_nonneg_left j r₂
  unfold offset uCost yGain zCost bonus
  simp only [div_eq_mul_inv,mul_inv_rev] at g ⊢
  linarith only [g,b]

/-- Only four scalars remain. The last two fields give complementary lower
bounds for the negative bending fraction, valid with freely chosen tests. -/
structure Obstruction (d u z Y : ℝ) : Prop where
  dn : 0 ≤ d
  cut : d < 0.416
  lo : 1/2 ≤ u
  hi : u ≤ 0.592
  zu : d*u ≤ z
  budget : u+2*z ≤ 1
  line : ∀ D L α r s x : ℝ, d ≤ D → 0 ≤ L → 0 < α → 0 < s → 0 ≤ x →
    0 ≤ bonus D L α →
    offset D r s-uCost D r*u+yGain D L α r s x*Y-zCost D L α r s x*z ≤ 0
  light : ∀ U c : ℝ, 2*c*u+2*(U+c)*z-1-c^2 ≤ (U^2-c^2)*Y
  heavy : ∀ H U c : ℝ, 0 < d → 1 < U → 0 ≤ c → 0 ≤ H → U*H ≤ 1.09*c →
    H*(1-(1+d)^2/4) < d → 0 ≤ fixedCost d H U c →
    (fixedCost d H U c+massCost U c*d/2)*u+massCost U c*z/2-
      (fixedCost d H U c+massCost U c*d)/4-1 ≤ (U^2-1)*Y

theorem Units.obstruction {l : ℝ} (h : Units k A t u z Y Q) (p : Lifted θ k 1)
    (j : Jet k v A) (b : near k A) (f : Control k l d)
    (cap : t ≤ 2) (upp : u ≤ 0.592) : Obstruction d u z Y := by
  have low : 1/2 ≤ u := by
    apply le_of_mul_le_mul_right _ h.ht
    linarith only [h.inv,cap]
  have m := mean_one p j.ck
  have q : 0 ≤ Q := nonneg_of_mul_nonneg_left (by rw [←h.deriv];exact f.deriv_nn j)
    (pow_pos h.ht 4)
  have y : 0 ≤ Y := nonneg_of_mul_nonneg_left (by rw [←h.bend];exact av_nn (fun _ => sq_nonneg _))
    (sq_pos_of_pos h.ht)
  refine ⟨f.nn,f.cut p j (h.norm.trans_le cap),low,upp,h.sector j f,h.mass_bound m j.ck,
    ?_,h.light j.ck m,?_⟩
  · intro D L a r s x i l₁ a₁ s₁ x₁ b₁
    exact affine_algebra f.nn q y i l₁ a₁ b₁
      (h.force j m f b l₁ a₁ r s₁) (h.tangent j f x₁)
  intro H U c dl hu hc hn top hit pos
  exact linear_price f.nn low (h.sector j f) hu hc pos
    (h.heavy f p j b cap dl hu hc hn top hit)

end ClosedSimilarity.OneTurn

#print axioms ClosedSimilarity.OneTurn.affine_algebra
#print axioms ClosedSimilarity.OneTurn.Units.obstruction
