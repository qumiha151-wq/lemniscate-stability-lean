import LengthGrowth.TwoEnds.CenterDifference

/-! # The continuous remainder is supported away from the far end and vanishes at zero input -/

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

def extraWeighted (x : Sources) (t s : ℝ) : ℂ :=
  Complex.ofReal (exp (η*t) * P.extra x t s)

open scoped Classical in
def centerLoad (x : Sources) : Forcing :=
  if h : ∃ g, Reads g (P.extraWeighted x) then h.choose else 0

theorem extra_zero (t : ℝ) (hs : 0 ≤ s) : P.extra 0 t s = 0 := by
  have e (i : Fin 2) (s : ℝ) (hs : 0 ≤ s) : P.low 0 i t s = 0 := by
    simp [low,map_zero,row,observe_eq _ _ hs,rep_zero s hs]
  have f (g : ℝ → ℝ) (hg : ∀ s, 0 ≤ s → g s = 0) : (∫ r in (0:ℝ)..s, g r) = 0 := by
    refine (intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) ?_).trans (by simp)
    rw [uIcc_of_le hs]
    exact fun x hx => hg x hx.1
  rw [extra,pairTerm,purePart,f (fun r => squarePart _ _ _ _)
    (by intro r hr; simp [squarePart,e _ _ hr])]
  simp [e _ _ hs,e _ _ (le_refl (0:ℝ))]

theorem center_zero : P.centerLoad 0 = 0 := by
  rw [centerLoad]
  split
  · rename_i h
    apply Lp.ext
    filter_upwards [h.choose_spec,Lp.coeFn_zero H 2 half] with t p j
    rw [j,Pi.zero_apply]
    apply Lp.ext
    filter_upwards [p,Lp.coeFn_zero ℂ 2 half,half_pos] with s b g hs
    rw [b,extraWeighted,P.extra_zero t hs.le,mul_zero,Complex.ofReal_zero,g]
    rfl
  · rfl

end Wing
namespace Gauge
namespace Strip
variable (S : Strip a η C)

theorem zero_norm (x : Sources) (t : ℝ) :
    endNorm (S.len t) (S.P.extra x t - S.P.extra 0 t) = endNorm (S.len t) (S.P.extra x t) := by
  unfold endNorm
  apply congrArg Real.sqrt
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with s hs
  rw [Pi.sub_apply,S.P.extra_zero t hs.1.le,sub_zero]

end Strip
end Gauge
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Wing.extra_zero
#print axioms LengthGrowth.TwoEnds.Motion.Wing.center_zero
