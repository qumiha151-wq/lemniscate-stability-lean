import BernoulliFlow.MeanDrift

/-! # A common derivative formula for the exact and comparison forces -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000

namespace BernoulliFlow


namespace Evolution

open LengthGrowth LengthGrowth.ActualFlow LengthGrowth.ActualFlow.ForwardImmersion
open ClosedSimilarity ClosedSimilarity.Turning OneTurnFlow
open Contraction Entry

open Smoothing (slice slice_eq Family)
variable {c : ForwardImmersion} {s t : ℝ}

def first (k v j : ℝ) := j+3/2*k^2*v
def second (k v a j : ℝ) := j+3*k*v^2+3/2*k^2*a

theorem first_d {k v a j : ℝ → ℝ} {x : ℝ}
    (dk : HasDerivAt k (v x) x) (da : HasDerivAt a (j x) x) :
    HasDerivAt (fun y => a y+k y^3/2) (first (k x) (v x) (j x)) x := by
  apply (da.add ((dk.pow 3).div_const 2)).congr_deriv
  unfold first;push_cast;ring

theorem second_d {k v j : ℝ → ℝ} {a u x : ℝ}
    (dk : HasDerivAt k (v x) x) (dv : HasDerivAt v a x) (dj : HasDerivAt j u x) :
    HasDerivAt (fun y => first (k y) (v y) (j y)) (second (k x) (v x) a u) x := by
  apply (dj.add (((dk.pow 2).const_mul (3/2)).mul dv)).congr_deriv
  unfold second;rw [Pi.pow_apply];push_cast;ring

theorem actual1 (c : ForwardImmersion) (t x : ℝ) :
    first (κ c t x) (κ₁ c t x) (curveJ c 3 t x)=forceN₁ c t x := by
  have h := first_d (κ_d c t x) (curveJ_d c 2 t x)
  rw [twoJ,←funext (force_id c t)] at h
  exact h.unique (forceN_d c t x)

theorem actual2 (c : ForwardImmersion) (t x : ℝ) :
    second (κ c t x) (κ₁ c t x) (κ₂ c t x) (curveJ c 4 t x)=forceN₂ c t x := by
  have h := second_d (κ_d c t x) (κ₁_d c t x) (curveJ_d c 3 t x)
  simp only [actual1] at h
  exact h.unique (forceN₁_d c t x)

theorem target1 (x : ℝ) :
    first (K x) (D x) (refJ 3 x)=K x*baseV x := by
  have i := first_d (K_d x) (refJ_d 2 x)
  rw [show (fun y => refJ 2 y+K y^3/2)=baseF by
    funext y;rw [ref_two,baseF];ring] at i
  exact i.unique (baseFd x)

theorem target2 (x : ℝ) :
    second (K x) (D x) (refJ 2 x) (refJ 4 x)=
      D x*baseV x+K x*(baseRate-K x*baseF x) := by
  have i := second_d (K_d x) (D_d x) (refJ_d 3 x)
  simp only [target1] at i
  rw [ref_two]
  exact i.unique ((K_d x).mul (baseVd x))
end Evolution

end BernoulliFlow

#print axioms BernoulliFlow.Evolution.actual1
#print axioms BernoulliFlow.Evolution.actual2
#print axioms BernoulliFlow.Evolution.target1
#print axioms BernoulliFlow.Evolution.target2
