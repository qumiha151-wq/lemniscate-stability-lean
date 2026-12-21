import LengthGrowth.TwoEnds.ArcLink

/-! # Real arm representatives and their traces at almost every time -/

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

open Arc
variable {V : Fin 5 → ℝ → ℝ}

def centerJet (x : Sources) (t : ℝ) (i : Fin 4) :=
  P.sign * exp (-η*t) * (boundary (sectionJet (P.space x).1 t) i).re

structure Sample (x : Sources) (t : ℝ) (V : Fin 5 → ℝ → ℝ) : Prop where
  link : ∀ i : Fin 4, Link (lengthAt l a.w t) (V i.castSucc) (V i.succ)
  values : ∀ s ∈ Icc 0 (lengthAt l a.w t), V 0 s = P.low x 0 t s ∧ V 1 s = P.low x 1 t s
  first : V 1 (lengthAt l a.w t) = 0
  third : V 3 (lengthAt l a.w t) = 0
  center : ∀ i : Fin 4, V i.castSucc 0 = P.centerJet x t i
  reads : ∀ᵐ s ∂endMeasure (lengthAt l a.w t), (fun i => V i s) = P.jet x t s

theorem samples (hl : 1 ≤ l) (hw : 0 ≤ a.w) (x : Sources) :
    ∀ᵐ t ∂half, ∃ V, P.Sample x t V := by
  filter_upwards [(P.domain x).spatial, P.jet_ae hl hw x] with t h k
  obtain ⟨f,_,_,r,d,b,j,p⟩ := h
  let A := lengthAt l a.w t
  let c := P.sign * exp (-η*t)
  let V := fun (i : Fin 5) (s : ℝ) => c * (f i s).re
  have ha : 0 < A := zero_lt_one.trans_le (hl.trans (length_min hw l t))
  have z (i : Fin 4) : Link A (V i.castSucc) (V i.succ) := from_segment ha.le (d i) c
  have e : ∀ᵐ s ∂endMeasure A, (fun i => V i s) = P.jet x t s := by
    filter_upwards [r] with s es
    funext i
    rw [show V i s = c * (f i s).re from rfl, es i]
    rfl
  refine ⟨V,z,?_,by simp [V,j],by simp [V,p],fun i => congrArg (fun z : ℂ => c*z.re) (b i),e⟩
  have sub : volume.restrict (Ioo 0 A) ≤ half :=
    Measure.restrict_mono (fun _ h => h.1) le_rfl
  have g : ∀ᵐ s ∂volume.restrict (Icc 0 A), V 0 s = P.low x 0 t s ∧ V 1 s = P.low x 1 t s := by
    unfold endMeasure at e
    rw [← restrict_Ioo_eq_restrict_Ioc] at e
    rw [← restrict_Ioo_eq_restrict_Icc]
    filter_upwards [ae_mono sub k,e,ae_restrict_mem measurableSet_Ioo] with s a₁ a₂ a₃
    exact ⟨(congrFun a₂ 0).trans (a₁ a₃.2).1.symm,(congrFun a₂ 1).trans (a₁ a₃.2).2.symm⟩
  have ct (i : Fin 4) : ContinuousOn (V i.castSucc) (Icc 0 A) := by
    rw [← uIcc_of_le ha.le]
    exact (z i).ac.continuousOn
  intro s hs
  exact ⟨Measure.eqOn_Icc_of_ae_eq volume ha.ne (g.mono fun _ h => h.1)
      (ct 0) (P.low_cont x 0 t).continuousOn hs,
    Measure.eqOn_Icc_of_ae_eq volume ha.ne (g.mono fun _ h => h.2)
      (ct 1) (P.low_cont x 1 t).continuousOn hs⟩

end Wing
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Wing.samples
