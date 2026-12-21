import LengthGrowth.TwoEnds.NeumannJet

/-! # Continuous classical right hand side and a spatial primitive of its projection error -/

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

variable {a T : ℝ} {n : ℕ}

variable {z : ℝ}

def rhs (t z : ℝ) :=
  Differential.generator (M.V t z) (M.P t z) (M.jet 2 t z) (M.jet 4 t z) (M.B t z)

def edge (ξ t z : ℝ) :=
  Green.flux (ξ/M.width t) (M.V t z) (M.P t z) (M.jet 2 t z) (M.jet 3 t z)
    (cos (ξ*z)) (sin (ξ*z))

theorem Solution.rhs_cont (h : M.Solution) (ha : 0 < a) (ht : a ≤ T) :
    ContinuousOn (Function.uncurry M.rhs) (Icc a T ×ˢ Icc (0:ℝ) 1) := by
  have q := (h.rows M ha ht 2 0).base.cont
  have j := (h.rows M ha ht 4 0).base.cont
  have v := h.curvature.continuousOn (s := Icc a T ×ˢ Icc (0:ℝ) 1)
  have p := h.slope.continuousOn (s := Icc a T ×ˢ Icc (0:ℝ) 1)
  exact (((((j.neg.sub ((continuousOn_const.mul (v.pow 2)).mul q)).sub
    ((continuousOn_const.mul v).mul (p.pow 2))).sub (continuousOn_const.mul (v.pow 5))).add
    (continuousOn_const.mul v)).add (h.transport.continuousOn.mul p))

theorem Solution.rhs_slice (h : M.Solution) (ht : 0 < t) :
    ContinuousOn (M.rhs t) (Icc 0 1) :=
  (h.rhs_cont M ht le_rfl).comp (f := fun z => (t,z)) ((continuous_const (y := t)).prodMk continuous_id').continuousOn
    (fun _ hz => ⟨left_mem_Icc.mpr le_rfl,hz⟩)

theorem Solution.dP (h : M.Solution) (ht : 0 < t) (hz : z ∈ Icc (0:ℝ) 1) :
    HasDerivWithinAt (M.P t) (M.width t*M.jet 2 t z) (Icc 0 1) z :=
  (h.derive M ht 1 hz).congr (fun _ j => (h.first M ht j).symm) (h.first M ht hz).symm

theorem Solution.edge_cont (h : M.Solution) (ht : 0 < t) (ξ : ℝ) :
    ContinuousOn (M.edge ξ t) (Icc 0 1) := by
  have j := (continuous_const (y := ξ)).mul (continuous_id' (X := ℝ))
  have c := (Real.continuous_cos.comp j).continuousOn (s := Icc 0 1)
  have b := (Real.continuous_sin.comp j).continuousOn (s := Icc 0 1)
  have u := (h.curvature.uncurry_left t).continuousOn (s := Icc 0 1)
  have p := (h.slope.uncurry_left t).continuousOn (s := Icc 0 1)
  exact ((((((h.row M ht 3).mul c).neg.sub ((continuousOn_const.mul (h.row M ht 2)).mul b)).add
    ((continuousOn_const.mul p).mul c)).add ((continuousOn_const.mul u).mul b)).sub
      (((continuousOn_const.mul (u.pow 2)).mul p).mul c))

end Data
end Neumann
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Neumann.Data.Solution.rhs_cont
