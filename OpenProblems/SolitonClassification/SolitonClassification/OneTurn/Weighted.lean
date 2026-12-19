import SolitonClassification.OneTurn.Units

/-! # A lower bound on the negative bending fraction from closure -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open ClosedSimilarity.Turning
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.OneTurn


open Minimum
variable {d l t u z Y Q U c H : ℝ} {θ k v A w : ℝ → ℝ}

def fixedCost (d H U c : ℝ) :=
  2*c*(0.9316+(1+U)*(1.062*d-0.538*d^3))-c^2+priceFloor d H U c
def massCost (U c : ℝ) := 2*c*(1+U)*0.316

theorem Price.expand (s : Price k w d) (ck : Continuous k) (U c : ℝ) :
    av (errorSq k w U c)=
      rms k^2+(U^2-1)*av (fun t => dip k t^2)+c^2-
      2*c*(av (fun t => k t*w t)+(1+U)*av (fun t => dip k t*w t)) := by
  have i (t : ℝ) : errorSq k w U c t =
      k t^2+(U^2-1)*dip k t^2+c^2*w t^2-2*c*(k t*w t+(1+U)*(dip k t*w t)) := by
    unfold errorSq
    rcases le_total 0 (k t) with p|p
    · rw [hill_eq p,dip_zero p];ring
    rw [hill_zero p,dip_eq p];ring
  have cw := s.cw
  have cd := dip_c ck
  rw [av_eq i,av_sub (by fun_prop) (by fun_prop),av_add (by fun_prop) (by fun_prop),
    av_add (by fun_prop) (by fun_prop),←rsq,av_sm,av_sm,s.sq,mul_one,av_sm,
    av_add (by fun_prop) (by fun_prop),av_sm]

theorem Price.bound (s : Price k w d) (ck : Continuous k)
    (hu : 1 < U) (hc : 0 ≤ c) (price : priceFloor d H U c ≤ av (errorSq k w U c)) :
    fixedCost d H U c + massCost U c * av (dip k) ≤
      rms k^2+(U^2-1)*av (fun t => dip k t^2) := by
  rw [s.expand ck] at price
  unfold fixedCost massCost
  have hn : 0 ≤ 2*c*(1+U) := mul_nonneg (by positivity) (by linarith)
  linarith only [price,mul_le_mul_of_nonneg_left s.charge hc,
    mul_le_mul_of_nonneg_left s.cost hn]

theorem Units.heavy (h : Units k A t u z Y Q) (f : Control k l d) (p : Lifted θ k 1)
    (j : Jet k v A) (b : ball k A) (cap : t ≤ 2) (dl : 0 < d)
    (hu : 1 < U) (hc : 0 ≤ c) (hn : 0 ≤ H) (top : U*H ≤ 1.09*c)
    (hit : H*(1-(1+d)^2/4) < d) :
    fixedCost d H U c*u^2+massCost U c*u*z ≤ 1+(U^2-1)*Y := by
  have r := h.norm.trans_le cap
  have t₁ := h.ht.trans_eq h.norm.symm
  obtain ⟨w,s,price⟩ := f.floor p j r dl (f.q_bound j b t₁ r) hc hn top hit
  have i := s.bound j.ck hu hc price
  rw [h.norm,h.bend,h.mass] at i
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos h.ht)
  linarith only [i,
    congrArg (fun x : ℝ => fixedCost d H U c*x^2) h.inv,
    congrArg (fun x : ℝ => massCost U c*z*t*x) h.inv]

/-- Linearize only after the geometric bound has been proved. -/
theorem linear_price (dn : 0 ≤ d) (ul : 1/2 ≤ u) (zu : d*u ≤ z)
    (hu : 1 < U) (hc : 0 ≤ c) (pos : 0 ≤ fixedCost d H U c)
    (y : fixedCost d H U c*u^2+massCost U c*u*z ≤ 1+(U^2-1)*Y) :
    (fixedCost d H U c+massCost U c*d/2)*u+massCost U c*z/2-
      (fixedCost d H U c+massCost U c*d)/4-1 ≤ (U^2-1)*Y := by
  have mb : 0 ≤ massCost U c := by
    have : 0 ≤ 1+U := by linarith only [hu]
    unfold massCost;positivity
  have a := mul_nonneg pos (sq_nonneg (u-1/2))
  have t := mul_nonneg mb (mul_nonneg (sub_nonneg.mpr ul)
    (show 0 ≤ z-d/2 by linarith only [zu,mul_le_mul_of_nonneg_left ul dn]))
  linarith only [a,t,y]

end ClosedSimilarity.OneTurn

#print axioms ClosedSimilarity.OneTurn.Price.bound
#print axioms ClosedSimilarity.OneTurn.Units.heavy
#print axioms ClosedSimilarity.OneTurn.linear_price
