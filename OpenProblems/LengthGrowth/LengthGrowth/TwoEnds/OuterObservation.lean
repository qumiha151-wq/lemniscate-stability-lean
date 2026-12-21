import LengthGrowth.TwoEnds.AllTurnEnergy

/-! # A unit-window bound on the second derivative at the moving endpoint -/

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

theorem observe_two {z : Jet} (h : EndSection l z) :
    ReadsOn l (observe (z 2) (z 3)) (z 2) := by
  obtain ⟨u,_,_,e,p,q,_⟩ := h
  filter_upwards [e,ae_restrict_mem (μ := volume) measurableSet_Ioc] with s j hs
  rw [read_section (f := z 2) (g := z 3) (u := u 2) (v := u 3) (p 2) (q 2) (e.mono fun _ k => k 3)
    (show s ∈ Icc 0 l from ⟨hs.1.le,hs.2⟩),j]



open Chart Arc
namespace Wing
variable (P : Wing l a.w η C)
variable {V : Fin 5 → ℝ → ℝ}

def outerBound (x : Sources) (t : ℝ) :=
  exp (-η*t) * (‖sectionJet (P.space x).1 t 2‖ + ‖sectionJet (P.space x).1 t 3‖)

theorem Sample.bound (j : P.Sample x t V) (h : 1 ≤ lengthAt l a.w t)
    (k : EndSection (lengthAt l a.w t) (sectionJet (P.space x).1 t)) :
    |V 2 (lengthAt l a.w t)| ≤ P.outerBound x t := by
  let A := lengthAt l a.w t
  have ha : 0 < A := zero_lt_one.trans_le h
  let z := sectionJet (P.space x).1 t
  let c := P.sign * exp (-η*t)
  have r := observe_two k
  have eq : V 2 =ᵐ[volume.restrict (Icc 0 A)] fun s => c * observe (z 2) (z 3) s := by
    rw [← restrict_Ioo_eq_restrict_Icc,restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [j.reads,r] with s e u
    exact (congrFun e 2).trans (congrArg (c * ·) u.symm)
  have v : ContinuousOn (V 2) (Icc 0 A) := by
    rw [← uIcc_of_le ha.le]
    exact (j.link 2).ac.continuousOn
  have w : Continuous (observe (z 2) (z 3)) :=
    observe_cont.comp ((continuous_const (y := (z 2,z 3))).prodMk continuous_id')
  have e := Measure.eqOn_Icc_of_ae_eq volume ha.ne eq v
    (continuous_const.mul w).continuousOn (right_mem_Icc.mpr ha.le)
  have b : |P.sign| = 1 := by
    rw [← sqrt_sq_eq_abs P.sign,sq,P.sign_square,sqrt_one]
  change |V 2 A| ≤ _
  rw [e,abs_mul,show |c| = exp (-η*t) by unfold c; rw [abs_mul,b,one_mul,
    abs_of_pos (exp_pos _)]]
  exact mul_le_mul_of_nonneg_left (observe_bound h r (right_mem_Icc.mpr ha.le))
    (exp_pos _).le

end Wing
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Wing.Sample.bound
