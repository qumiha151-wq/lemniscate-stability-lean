import LengthGrowth.TwoEnds.LocalWindow

/-! # Canonical real representatives of spatial sections on the two moving arms -/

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

variable {x y : Sources}


variable {f g : H} {Y : Fields} {p : ℝ → LowJet} {i : Fin 2}

theorem read_section {u v : ℝ → ℂ} (k : Segment l u v)
    (z : u 0 = rep f g 0) (e : v =ᵐ[endMeasure l] ⇑g) (hs : s ∈ Icc 0 l) :
    observe f g s = (u s).re := by
  have j : (∫ x in (0:ℝ)..s, (v x).re) = readPrimitive g s := by
    rw [readPrimitive,max_eq_left hs.1]
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le hs.1]
    exact ae_mono (Measure.restrict_mono (Ioc_subset_Ioc le_rfl hs.2) le_rfl)
      (e.mono fun _ h => congrArg Complex.re h)
  rw [observe,← j,← z,← k.real_primitive hs]
  abel

def OnArm (l : ℝ) (d : LowJet) : Prop :=
  (∀ i, ReadsOn l (row d i) (d i.castSucc)) ∧ row d 1 l = 0

theorem section_rows {z : Jet} (k : EndSection l z)
    (j : ∀ i : Fin 3, d i = z (lowIndex i)) (hl : 0 ≤ l) :
    OnArm l d := by
  obtain ⟨u,_,_,e,p,q,b,_⟩ := k
  have r (i : Fin 2) (s : ℝ) (hs : s ∈ Icc 0 l) :
      row d i s = (u (lowIndex i.castSucc) s).re := by
    rw [row,j,j]
    refine read_section (v := u (lowIndex i.succ)) ?_ ?_ (e.mono fun _ h => h _) hs
    · exact p i.castSucc.castSucc
    · exact q i.castSucc.castSucc
  refine ⟨fun i => ?_,?_⟩
  · filter_upwards [e,ae_restrict_mem (μ := volume) measurableSet_Ioc] with s z hs
    rw [r i s ⟨hs.1.le,hs.2⟩,z,j]
  · rw [r 1 l ⟨hl,le_rfl⟩]
    change (u 1 l).re = _
    simp [b]

theorem rows_ae (k : ArmRegular l w η Y) (e : Follows Y p) (hl : ∀ t, 1 ≤ lengthAt l w t) :
    ∀ᵐ t ∂half, OnArm (lengthAt l w t) (p t) := by
  filter_upwards [k.spatial,e.2] with t y z
  exact section_rows y z (zero_le_one.trans (hl t))

end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.read_section
#print axioms LengthGrowth.TwoEnds.Motion.section_rows
#print axioms LengthGrowth.TwoEnds.Motion.rows_ae
