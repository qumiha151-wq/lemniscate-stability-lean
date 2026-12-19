import SolitonClassification.OneTurn.Dual

/-! # Dimensionless moment inequalities from the two tests -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open ClosedSimilarity.Turning
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.OneTurn


open Minimum

/-- t is RMS curvature, u its reciprocal. The three nonnegative moments
z, Y and Q have weights one, two and four under this normalization. -/
structure Units (k A : ℝ → ℝ) (t u z Y Q : ℝ) : Prop where
  ht : 0 < t
  norm : rms k=t
  inv : u*t=1
  mass : av (dip k)=z*t
  bend : av (fun r => dip k r^2)=Y*t^2
  deriv : av (slopeMass k A)=Q*t^4

variable {k v A θ w : ℝ → ℝ} {t u z Y Q d l L α r s x U c H : ℝ}

theorem normalize (A : ℝ → ℝ) (p : 0 < rms k) :
    ∃ u z Y Q, Units k A (rms k) u z Y Q := by
  refine ⟨(rms k)⁻¹,av (dip k)/rms k,av (fun t => dip k t^2)/rms k^2,
    av (slopeMass k A)/rms k^4,p,rfl,inv_mul_cancel₀ p.ne',?_,?_,?_⟩
  all_goals field_simp

theorem Units.positive (h : Units k A t u z Y Q) : 0 < u :=
  pos_of_mul_pos_left (h.inv.symm ▸ one_pos : 0 < u*t) h.ht.le

theorem Units.mass_bound (h : Units k A t u z Y Q) (m : av k=1) (ck : Continuous k) :
    u+2*z ≤ 1 := by
  have p := abs_avg ck m
  rw [h.norm,h.mass] at p
  apply le_of_mul_le_mul_right _ h.ht
  linarith only [h.inv,p]

theorem Units.sector (h : Units k A t u z Y Q) (j : Jet k v A)
    (f : Control k l d) : d*u ≤ z := by
  have p := f.total j.ck j.pk
  rw [h.mass] at p
  apply le_of_mul_le_mul_right _ h.ht
  rw [mul_assoc,h.inv,mul_one];exact p

theorem Units.tangent (h : Units k A t u z Y Q) (j : Jet k v A)
    (f : Control k l d) (hx : 0 ≤ x) :
    4*(3*x^2*Y-2*x^3*z) ≤ 27*d^2*Q := by
  have p := f.nash j (mul_nonneg hx h.ht.le)
  rw [h.mass,h.bend,h.deriv] at p
  apply le_of_mul_le_mul_right _ (pow_pos h.ht 4)
  linarith only [p]

theorem cubic (ck : Continuous k) :
    av (fun t => k t^3) = av (fun t => hill k t^3)-av (fun t => dip k t^3) := by
  have cd := dip_c ck
  have ch := hill_c ck
  rw [←av_sub (by fun_prop) (by fun_prop)]
  apply av_eq
  intro t
  rcases le_total 0 (k t) with p|p
  · rw [hill_eq p,dip_zero p];ring
  rw [hill_zero p,dip_eq p];ring

theorem Units.cubic_bound (h : Units k A t u z Y Q) (j : Jet k v A)
    (m : av k=1) (f : Control k l d) (r : ℝ) (ha : 0 < α) :
    (4*r*(1-Y)-2*r^2*(u+z)-u-α*Q-9*d^2/α*Y)*t^4 ≤
      t*(2*av (fun r => k r^3)-t^2) := by
  have a := positive_cubic j.ck m (r*t)
  have b := f.negative_cubic j ha t
  rw [h.norm,h.bend,h.mass] at a
  rw [h.bend,h.deriv] at b
  rw [cubic j.ck]
  linarith only [mul_le_mul_of_nonneg_left a h.ht.le,b,
    congrArg (fun a : ℝ => (2*r^2+1)*t^3*a) h.inv]

theorem Units.force (h : Units k A t u z Y Q) (j : Jet k v A)
    (m : av k=1) (f : Control k l d) (b : near k A)
    (hl : 0 ≤ L) (ha : 0 < α) (r : ℝ) (hs : 0 < s) :
    4*r*(1-Y)-2*r^2*(u+z)-u-9*d^2/α*Y+L*Y+(L*R d-α)*Q ≤
      (1+2*L*z+L^2*Y+1.002*s^2)/(2*s) := by
  have a := h.cubic_bound j m f r ha
  have y := f.mixed j b m h.ht h.norm hl hs
  rw [h.mass,h.bend,h.deriv] at y
  rw [le_div_iff₀ (by positivity : 0 < 2*s)]
  apply le_of_mul_le_mul_right _ (pow_pos h.ht 4)
  linarith only [y,mul_le_mul_of_nonneg_left a hs.le]

theorem Units.light (h : Units k A t u z Y Q) (ck : Continuous k) (m : av k=1)
    (U c : ℝ) :
    2*c*u+2*(U+c)*z-1-c^2 ≤ (U^2-c^2)*Y := by
  have cd := dip_c ck
  have i (s : ℝ) : 0 ≤ t^2+(-2*t*c)*k s+(-2*t*(U+c))*dip k s+
      c^2*k s^2+(U^2-c^2)*dip k s^2 := by
    rcases le_total 0 (k s) with p|p
    · rw [dip_zero p];linarith only [sq_nonneg (t-c*k s)]
    rw [dip_eq p];linarith only [sq_nonneg (t+U*k s)]
  have r := av_nn i
  simp (disch := fun_prop) only [av_add,av_sm,av_c,←rsq,m,h.norm,h.mass] at r
  rw [rsq (dip k),h.bend] at r
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos h.ht)
  linarith only [r,congrArg (fun y : ℝ => c*t*y) h.inv]

end ClosedSimilarity.OneTurn

#print axioms ClosedSimilarity.OneTurn.Units.tangent
#print axioms ClosedSimilarity.OneTurn.Units.force
#print axioms ClosedSimilarity.OneTurn.Units.light
