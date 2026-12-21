import LengthGrowth.TwoEnds.RealLinearRow

/-! # Identifying every low weighted jet with its continuous representative -/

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


open Chart
namespace Wing
variable (P : Wing l a.w η C)

theorem follows_ae (x : Sources) :
    ∀ᵐ t ∂half, P.path t x = lowField (P.space x).1 t := by
  filter_upwards [(P.follows x).2] with t h
  exact funext h

theorem row_reading (hl : 1 ≤ l) (hw : 0 ≤ a.w) (x : Sources) (ht : 0 ≤ t)
    (p : P.path t x = lowField (P.space x).1 t) (i : Fin 2) :
    ∀ᵐ s ∂half, s < lengthAt l a.w t →
      row (P.path t x) i s = P.sampleJet x t s (lowIndex i.castSucc) := by
  have f := (P.on hl hw x ht).1 i
  rw [ReadsOn,endMeasure] at f
  filter_upwards [ae_restrict_of_ae ((ae_restrict_iff' measurableSet_Ioc).mp f),half_pos]
    with s e hs he
  rw [e ⟨hs,he.le⟩,p]
  rfl

theorem jet_ae (hl : 1 ≤ l) (hw : 0 ≤ a.w) (x : Sources) :
    ∀ᵐ t ∂half, ∀ᵐ s ∂half, s < lengthAt l a.w t →
      P.low x 0 t s = P.jet x t s 0 ∧ P.low x 1 t s = P.jet x t s 1 := by
  filter_upwards [P.follows_ae x,half_pos] with t p ht
  filter_upwards [P.row_reading hl hw x ht.le p 0,P.row_reading hl hw x ht.le p 1]
    with s u v hs
  rw [low,low,u hs,v hs]
  exact ⟨rfl,rfl⟩

end Wing
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Wing.follows_ae
#print axioms LengthGrowth.TwoEnds.Motion.Wing.jet_ae
