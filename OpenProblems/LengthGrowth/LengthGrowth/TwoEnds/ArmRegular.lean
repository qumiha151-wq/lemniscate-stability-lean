import LengthGrowth.TwoEnds.ArmReal

/-! # Simultaneous real, spatial, and temporal conditions for the two-arm construction -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows

open Edge
variable {x y : Jet} {a : Profile} {K : E →L[ℂ] H} {J : D →L[ℂ] H}

variable {η : ℝ}

open Join
variable {L : ℝ → ℝ} {w l : ℝ}

structure ArmRegular (l w η : ℝ) (Y : Fields) : Prop where
  realSpace : ∀ i, realLoad (Y.1 i) = Y.1 i
  realTime : realLoad Y.2 = Y.2
  spatial : ∀ᵐ t ∂half, EndSection (lengthAt l w t) (sectionJet Y.1 t)
  temporal : WeakOn l w η (Y.1 0) Y.2
  spaceSupport : ∀ i, Supported (lengthAt l w) (Y.1 i)
  timeSupport : Supported (lengthAt l w) Y.2

private theorem load_smul (r : ℝ) (F : Forcing) :
    realLoad ((r : ℂ) • F) = (r : ℂ) • realLoad F := by
  change realLoad (algebraMap ℝ ℂ r • F) = algebraMap ℝ ℂ r • realLoad F
  rw [IsScalarTower.algebraMap_smul, IsScalarTower.algebraMap_smul, map_smul]

theorem SideWindows.regular {M : ArmModel a} (P : SideWindows l a.w)
    {p : Time Free} {q v : Time H} {u : Time E} {g j : Forcing}
    (hf : Matching.Front a) (hl : 5 ≤ l) (hw : 0 ≤ a.w)
    (h : Response M.onArm η (realLoad g) p q)
    (k : Response evenA η (realLoad j) u v) :
    ArmRegular l a.w η (P.fields p q u v) := by
  have hL (t) := hl.trans (length_min hw _ t)
  have one (t) : 1 ≤ lengthAt l a.w t := by linarith [hL t]
  refine ⟨?_,?_,P.spatial p u hL,arm_time_weak (by linarith) hw P h k,
    P.space_out p u one,P.time_out p q u v one⟩
  · intro i
    have hs : (-1:ℂ)^i.val = ((-1:ℝ)^i.val : ℝ) := by simp
    change realLoad (P.space p u i) = P.space p u i
    rw [space,map_add,hs,load_smul,P.R.real,P.b.real h,P.e.real k]
  · have hr (z : E) (hz : ∀ i, realH (z.val i) = z.val i) : realH (evenA z) = evenA z :=
      (even_real z).trans (congrArg evenA (Subtype.ext (funext hz)))
    change realLoad (P.time p q u v) = P.time p q u v
    rw [time,map_add,P.R.real,map_add,load_smul,P.e.real k,
      localRate_real P.d h (realLoad_eq (realLoad_real g)) (M.preserves hf),
      localRate_real P.d k (realLoad_eq (realLoad_real j)) hr]

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.SideWindows.regular
