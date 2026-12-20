import LengthGrowth.TwoEnds.DrawLoop

/-! # Smooth immersed loops of length four times the scale, six simple inflections and any allowed turn -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows LengthGrowth.RotatingFront.Rows.Join

open Real

variable {a : Profile} {M L R : ℝ} {n : ℤ} {k f g : ℝ → ℝ}

open LengthGrowth.Inflections

variable {X Y θ K : ℝ → ℝ} {r : ℝ}

theorem realize_initial {u : ℝ → ℝ} {d : ℝ} (ha : Matching.Front a)
    (p : FixedSize u L d) (h : Initial a n M L u) :
    ∃ X Y θ, PlaneLoop n (rate M L) X Y θ (signedK X Y) ∧
      signedK X Y = doubled M L (joinedCut a M L+u) ∧
      (∀ x, normSpeed X Y x = rate M L) ∧
      planeLength X Y = 2*(M+L) ∧ SixSimple (signedK X Y) := by
  have c := smooth_doubled ha h.left h.right p
  obtain ⟨X,Y,g⟩ := h.matched.realization h.cont (by linarith [h.left,h.right]) c
  refine ⟨X,Y,azimuth M L (joinedCut a M L+u),?_,g.signed,g.speed,g.length.trans (by unfold rate; ring),?_⟩
  · rw [g.signed]
    exact g
  rw [g.signed]
  exact h.six

theorem every_class :
    ∃ (a : Profile) (D : ℝ), Matching.Front a ∧ Clear a ∧ 0 < D ∧
      ∀ᶠ R : ℝ in atTop, ∀ n : ℤ, |n*π| ≤ R →
        ∃ u X Y θ : ℝ → ℝ,
          FixedSize u (plusEnd n R) (D*exp (-R/256)/plusEnd n R) ∧
          PlaneLoop n R X Y θ (signedK X Y) ∧
          signedK X Y = doubled (minusEnd n R) (plusEnd n R)
            (joinedCut a (minusEnd n R) (plusEnd n R)+u) ∧
          (∀ x, normSpeed X Y x = R) ∧ planeLength X Y = 4*R ∧
          SixSimple (signedK X Y) := by
  obtain ⟨a,D,p,c,d,t⟩ := initial_matching
  refine ⟨a,D,p,c,d,?_⟩
  filter_upwards [t] with R i
  intro n v
  have b := abs_le.mp v
  have j : minusEnd n R ∈ Icc (R/2) (2*R) := by unfold minusEnd; constructor <;> linarith
  have k : plusEnd n R ∈ Icc (R/2) (2*R) := by unfold plusEnd; constructor <;> linarith
  obtain ⟨u,q,r⟩ := i _ j _ k n (by unfold minusEnd plusEnd; ring)
  obtain ⟨X,Y,θ,g,w,h,_,z⟩ := realize_initial p q r
  have e : rate (minusEnd n R) (plusEnd n R) = R := by unfold rate minusEnd plusEnd; ring
  rw [e] at g h
  exact ⟨u,X,Y,θ,q,g,w,h,g.length,z⟩

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.realize_initial
#print axioms LengthGrowth.TwoEnds.every_class
