import LengthGrowth.TwoEnds.WholePrimitive
import LengthGrowth.ActualFlow.StripIntegral

/-! # A closed fixed interval system with only first order data in its forcing -/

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

namespace Neumann


namespace Data
variable (M : Data) {ξ : ℝ}

def density (t z : ℝ) := M.width t * Wing.energy (M.V t z) (M.P t z)

def speed (t : ℝ) := -(∫ z in (0:ℝ)..1, M.density t z)

theorem Regular.density (k : M.Regular) : Continuous (Function.uncurry M.density) :=
  (k.width.comp continuous_fst).mul ((k.slope.pow 2).add
    ((continuous_const.sub (k.curvature.pow 4)).div_const _))

theorem Regular.speed (k : M.Regular) : Continuous M.speed :=
  ((moving_integral (k.density M)).comp (continuous_id'.prodMk continuous_const)).neg

structure Solution : Prop extends M.Modal where
  spatial : ∀ t, 0 ≤ t → ∀ z ∈ Icc (0:ℝ) 1,
    HasDerivWithinAt (M.V t) (M.width t*M.P t z) (Icc 0 1) z
  flat : ∀ t, 0 ≤ t → M.P t 0 = 0 ∧ M.P t 1 = 0
  edges : ∀ t, 0 ≤ t → M.B t 0 = 0 ∧ M.B t 1 = 0
  length : ∀ t, 0 < t → HasDerivAt M.width (M.speed t) t
  flux : ∀ t, 0 ≤ t → ∀ z ∈ Icc (0:ℝ) 1,
    M.B t z = stripPrimitive M.density t z - M.V t z * M.P t z

end Data
end Neumann

namespace System
variable (D : System a n R l m η C B)

theorem Evolution.fixed_interval (e : D.Evolution x) : (D.data x).Solution := by
  refine ⟨e.modal D,fun _ ht _ hz => e.slope D ht hz,fun _ ht => e.flat D ht,
    fun _ ht => e.drift_ends D ht,?_,?_⟩
  · intro t ht
    exact ((e.good D).size.d t ht).congr_deriv (e.total D ht.le)
  intro t ht z hz
  change D.drift x t z = ((∫ y in (0:ℝ)..z, (D.frame x).width t * D.potential x t y) -
    z * (∫ y in (0:ℝ)..1, (D.frame x).width t * D.potential x t y)) - D.V x t z * D.P x t z
  rw [e.transport D ht hz,e.total D ht]
  ring

end System

theorem neumann_solution (h : Matching.Front a) :
    ∃ η C B : ℝ, 0 < η ∧ η < a.w/1024 ∧ 1 ≤ C ∧ 0 < B ∧
      ∀ᶠ R : ℝ in atTop, ∀ n : ℤ, |(n:ℝ)*π| ≤ R →
        ∃ (D : System a n R (plusEnd n R) (minusEnd n R) η C B) (x : Sources),
          D.Evolution x ∧ (D.data x).Solution := by
  obtain ⟨η,C,B,p,j,c,b,q⟩ := reference_evolution h
  refine ⟨η,C,B,p,j,c,b,?_⟩
  filter_upwards [q] with R v
  intro n k
  obtain ⟨D,x,e⟩ := v n k
  exact ⟨D,x,e,e.fixed_interval D⟩

end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.neumann_solution
#print axioms LengthGrowth.TwoEnds.Motion.System.Evolution.fixed_interval
