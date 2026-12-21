import LengthGrowth.TwoEnds.ArmMomentRule

/-! # Geometry of an expanding arm in a fixed unit parameter -/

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

namespace Grid
variable {ξ ε z : ℝ}

structure Rate (u v : ℝ → ℝ) : Prop where
  c : Continuous u
  r : Continuous v
  d : ∀ t, 0 < t → HasDerivAt u (v t) t

theorem Rate.smooth (h : Rate u v) (ht : 0 < t) : ContDiffAt ℝ 1 u t := by
  have p := uniqueDiffOn_Ioi (0:ℝ)
  have j : ContDiffOn ℝ 1 u (Ioi 0) := by
    rw [contDiffOn_one_iff_derivWithin p]
    refine ⟨fun t ht => (h.d t ht).differentiableAt.differentiableWithinAt,
      h.r.continuousOn.congr fun t k => ?_⟩
    exact (h.d t k).hasDerivWithinAt.derivWithin (p t k)
  exact j.contDiffAt (Ioi_mem_nhds ht)

structure Frame where
  offset : ℝ → ℝ
  width : ℝ → ℝ
  left : ℝ → ℝ
  total : ℝ → ℝ

structure Frame.Good (F : Frame) : Prop where
  shift : Rate F.offset F.left
  size : Rate F.width F.total
  positive : ∀ t, 0 < F.width t

structure Panel where
  sign : ℝ
  L : ℝ → ℝ
  w : ℝ
  b : ℝ → ℝ
  r : ℝ → ℝ

structure Panel.Good (P : Panel) : Prop where
  stretch : Rate P.L (fun _ => P.w)
  slide : Rate P.b P.r
  unit : |P.sign| = 1
  safe : ∀ t, Shape.Allowed (P.L t) (P.b t)

namespace Panel
variable (P : Panel)

def X (t u : ℝ) := P.L t * u + P.b t * (1-χ u)
def J (t u : ℝ) := P.L t - P.b t * deriv χ u
def Y (t u : ℝ) := P.w * u + P.r t * (1-χ u)
def I (t u : ℝ) := P.w - P.r t * deriv χ u

theorem space (t u : ℝ) : HasDerivAt (P.X t) (P.J t u) u := by
  have e := (χ_smooth.differentiable (by simp) u).hasDerivAt
  apply (((hasDerivAt_id' u).const_mul (P.L t)).add
    ((e.const_sub 1).const_mul (P.b t))).congr_deriv
  rw [J]; ring

theorem mixed (t u : ℝ) : HasDerivAt (P.Y t) (P.I t u) u := by
  have e := (χ_smooth.differentiable (by simp) u).hasDerivAt
  apply (((hasDerivAt_id' u).const_mul P.w).add
    ((e.const_sub 1).const_mul (P.r t))).congr_deriv
  rw [I]; ring

theorem Good.travel (h : P.Good) (ht : 0 < t) (u : ℝ) :
    HasDerivAt (fun r => P.X r u) (P.Y t u) t :=
  ((h.stretch.d t ht).mul_const u).add ((h.slide.d t ht).mul_const (1-χ u))

theorem Good.expand (h : P.Good) (ht : 0 < t) (u : ℝ) :
    HasDerivAt (fun r => P.J r u) (P.I t u) t :=
  (h.stretch.d t ht).sub ((h.slide.d t ht).mul_const (deriv χ u))

end Panel
end Grid
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Grid.Panel.Good.travel
#print axioms LengthGrowth.TwoEnds.Motion.Grid.Panel.mixed
