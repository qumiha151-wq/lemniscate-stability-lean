import LengthGrowth.TwoEnds.ArcPowers

/-! # A fourth order chain with the Jacobian in each derivative -/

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

namespace Arc
variable {f g p q : ℝ → ℝ}

theorem classical (hl : 0 ≤ l) (hf : ContinuousOn f (Icc 0 l))
    (hg : ContinuousOn g (Icc 0 l)) (d : ∀ s ∈ Ioo 0 l, HasDerivAt f (g s) s) :
    Link l f g := by
  have hi : IntervalIntegrable g volume 0 l := hg.intervalIntegrable_of_Icc hl
  apply from_primitive hl hi
  intro s hs
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1
    (hf.mono (Icc_subset_Icc_right hs.2)) (fun r hr => d r ⟨hr.1,hr.2.trans_le hs.2⟩)
    ((hg.mono (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1)).symm

structure Tower (l : ℝ) (J f g p q r : ℝ → ℝ) : Prop where
  zero : Link l f (fun s => J s*g s)
  one : Link l g (fun s => J s*p s)
  two : Link l p (fun s => J s*q s)
  three : Link l q (fun s => J s*r s)
  first_end : g l = 0
  third_end : q l = 0

end Arc

open Chart Arc
namespace Wing
variable (P : Wing l a.w η C)
variable {V : Fin 5 → ℝ → ℝ}

def J (x : Sources) (t : ℝ) := jac (lengthAt l a.w t) (P.move x t)

theorem Sample.tower (h : P.Sample x t V) (hf : Matching.Front a) (hl : 1 ≤ l)
    (ht : 0 ≤ t) (hb : |P.move x t| * Join.bound ≤ 1/2) :
    let A := lengthAt l a.w t
    let b := P.move x t
    Tower A (P.J x t) (P.curvature x t) (P.slope x t)
      (Shape.two a A b V) (Shape.three a A b V) (Shape.four a A b V) := by
  intro A b
  have hw : 0 ≤ a.w := by linarith [hf.freq.1]
  have k : Shape.Allowed A b := ⟨hl.trans (length_min hw l t),hb⟩
  have ha := zero_le_one.trans k.length
  have e : EqOn (P.slope x t) (Shape.one a A b V) (Icc 0 A) := by
    intro s hs
    rw [slope,Shape.one,Shape.K,iteratedDeriv_one,(h.values _ hs).2]
    rfl
  refine ⟨?_,(Shape.one_link a k h.link).replace ha e (fun _ _ => rfl),
    Shape.two_link a k h.link,Shape.three_link a k h.link,P.slope_end hl hw x ht,?_⟩
  · have cj : Continuous (P.J x t) :=
      continuous_iff_continuousAt.mpr fun s => (jac_rule A b s).continuousAt
    have cp : ContinuousOn (P.slope x t) (Icc 0 A) := by
      have r := (Shape.one_link a k h.link).ac.continuousOn
      rw [uIcc_of_le ha] at r
      exact r.congr e
    have cf : Continuous (P.curvature x t) :=
      (truncated_smooth a A).continuous.add (P.low_cont x 0 t)
    exact Arc.classical ha cf.continuousOn (cj.continuousOn.mul cp) fun s hs =>
      (P.derivative_curvature hl hw x ht hb (Ioo_subset_Icc_self hs)).hasDerivAt
        (Icc_mem_nhds hs.1 hs.2)
  · have j : V 1 A = 0 := h.first
    have p : V 3 A = 0 := h.third
    have c : change 2 A b A = 0 := by
      rw [change,cutoff_out k.length (.inr (by linarith)) (by decide : 0 < 2),mul_zero]
    rw [Shape.three,Shape.K,(mixed_truncated hf k.length).2.2.2,Differential.third,j,p,c]
    ring

end Wing
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Arc.classical
#print axioms LengthGrowth.TwoEnds.Motion.Wing.Sample.tower
