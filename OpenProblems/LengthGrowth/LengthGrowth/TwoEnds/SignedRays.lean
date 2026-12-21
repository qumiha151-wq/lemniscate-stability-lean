import LengthGrowth.TwoEnds.RayComparison

/-! # The two arclength intervals obey a common round-end estimate -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 420000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows
open Join Quarter Cut Closing
open Real
open LengthGrowth.Inflections
namespace Motion

variable {a : Profile} {R m l w A B C η s t : ℝ} {n : ℤ}
variable {u v : ℝ → ℝ} {d : LowJet}

variable {L : ℝ → ℝ}

variable {x y : Sources}


open Gauge
namespace System
variable (D : System a n R l m η C B)


variable {z : ℝ}

open LengthGrowth.Winding
variable {r δ : ℝ}

def ray (x : Sources) (t r z : ℝ) := D.arcIndex x t (r*z)

def centre (x : Sources) (t : ℝ) := (D.data x).locus t (D.arcIndex x t 0)
def arm (x : Sources) (t r z : ℝ) := (D.data x).locus t (D.ray x t r z)

theorem ray_deriv (x : Sources) (t r z : ℝ) :
    HasDerivAt (D.ray x t r) (r/(D.data x).width t) z := by
  apply ((((hasDerivAt_id' z).const_mul r).add_const
    (D.span x t).2).div_const ((D.data x).width t)).congr_deriv
  rw [mul_one]

theorem ray_cont (x : Sources) (t r : ℝ) : Continuous (D.ray x t r) :=
  continuous_iff_continuousAt.mpr fun z => (D.ray_deriv x t r z).continuousAt

abbrev FrontRay (x : Sources) (t A δ r : ℝ) :=
  let q := D.ray x t (δ*r)
  let M := D.data x
  Winding.Approximation a.k (body a) A r (exp (-η*t)/100)
    (M.rayCurvature t δ q) (M.rayPlace t δ q) (fun z => Winding.spin (M.rayTheta t q z))

theorem Evolution.front_ray (e : D.Evolution x) (b : Accurate R a.w η C)
    (p : RoundEnd a.k (body a) A) (ht : 0 ≤ t) (j : δ = 1 ∨ δ = -1)
    (hr : 0 < r) (k : δ*r ∈ Icc (-(D.span x t).2) (D.span x t).1) :
    D.FrontRay x t A δ r := by
  have a₁ := e.coupled.positive t
  have m : δ*δ = 1 := by rcases j with rfl|rfl <;> norm_num
  apply (e.fixed_interval D).toRegular.ray_control _ p m hr (D.ray_deriv x t (δ*r))
  intro z hz
  have i : δ*r*z ∈ Icc (-(D.span x t).2) (D.span x t).1 := by
    rcases le_total 0 (δ*r) with h|h
    · exact ⟨(neg_nonpos.mpr a₁.2.le).trans (mul_nonneg h hz.1),
        (mul_le_of_le_one_right h hz.2).trans k.2⟩
    exact ⟨k.1.trans (le_mul_of_le_one_right h hz.2),
      (mul_nonpos_of_nonpos_of_nonneg h hz.1).trans a₁.1.le⟩
  have v := (e.accuracy D b ht (e.index_mem D i)).1
  rw [e.index_eq D] at v
  change |δ*D.V x t (D.arcIndex x t (δ*r*z)) - a.k (r*z)| ≤ _
  rcases j with rfl|rfl
  · simpa only [one_mul] using v
  rw [neg_one_mul,neg_one_mul,neg_mul,neg_sub_left,abs_neg]
  rw [neg_one_mul,neg_mul,(D.right.front.parity _).1] at v
  simpa only [sub_neg_eq_add,add_comm] using v

end System
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.System.Evolution.front_ray
