import LengthGrowth.TwoEnds.ResidualWeight

/-! # Lift the stationary truncation errors into the genuine field and endpoint data spaces -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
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

variable {i : ℝ}

def weightedField (a : Profile) (l η t x : ℝ) : ℂ :=
  ((exp (η*t) * staticField a l t x : ℝ) : ℂ)

def weightedRate (a : Profile) (l η t : ℝ) : ℝ := exp ((η/2)*t) * staticRate a l t

structure ArmInput (a : Profile) (l η A : ℝ) where
  g : Forcing
  b : Speed
  field : Reads g (weightedField a l η)
  rate : ⇑b =ᵐ[half] weightedRate a l η
  g_size : ‖g‖ ≤ A
  b_size : ‖b‖ ≤ A

theorem independent_arm (h : Matching.Front a) (k : 0 < η) (j : η ≤ a.w/1024) :
    ∃ C : ℝ, 0 < C ∧ ∀ R, 2 ≤ R → ∀ l, R/2 ≤ l →
      Nonempty (ArmInput a l η (C * exp (-(1/512)*R))) := by
  obtain ⟨D,d,v⟩ := static_bounds h k j
  refine ⟨D*(sqrt η)⁻¹,by positivity,fun R r l p => ?_⟩
  have hl : 1 ≤ l := by linarith
  have e := v R r l p
  have c : Continuous (Function.uncurry (weightedField a l η)) :=
    Complex.continuous_ofReal.comp
      ((continuous_const.mul continuous_fst).rexp.mul (static_field_cont h hl))
  have o (t x : ℝ) (hx : lengthAt l a.w t ≤ x) : weightedField a l η t x = 0 := by
    rw [weightedField,static_out h hl t x hx,mul_zero,Complex.ofReal_zero]
  obtain ⟨f,u,hf⟩ := continuous_slices c (length_cont l a.w) o
  let A := D*exp (-(1/512)*R)
  have y : ∀ᵐ t ∂half, ‖f t‖ ≤ A * fade η t := by
    filter_upwards [half_pos] with t ht
    rw [scaled_endNorm (hf t) (L := lengthAt l a.w t)
      (fun x hx => by rw [static_out h hl t x hx,mul_zero])]
    exact (e t ht.le).1
  have w : Continuous (weightedRate a l η) :=
    (continuous_const.mul continuous_id).rexp.mul (static_rate_cont h hl)
  have z : ∀ᵐ t ∂half, ‖weightedRate a l η t‖ ≤ A * fade η t := by
    filter_upwards [half_pos] with t ht
    exact (e t ht.le).2
  obtain ⟨g,x,ng⟩ := fade_lift k u.aestronglyMeasurable y
  obtain ⟨b,i,nb⟩ := fade_lift k w.aestronglyMeasurable z
  rw [mul_right_comm D]
  refine ⟨g,b,?_,i,ng,nb⟩
  filter_upwards [x] with t ht
  rw [ht]
  exact hf t

end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.independent_arm
