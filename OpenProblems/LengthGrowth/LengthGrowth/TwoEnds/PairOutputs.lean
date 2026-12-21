import LengthGrowth.TwoEnds.PairBound

/-! # Both spatial and temporal solutions share four center traces -/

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

variable {m : ℝ} {M : ArmModel a}
variable (c : ArmSolver M η) (r : Chart evenA η)
variable (P : SideWindows l a.w) (Q : SideWindows m a.w)

def pairOutput : Loads →L[ℝ] PairFields :=
  (armOutput c r P Q).prod ((armOutput c r Q P).comp swapLoads)

theorem pairOutput_apply (g : Loads) :
    pairOutput c r P Q g = (armOutput c r P Q g,armOutput c r Q P g.swap) := rfl

theorem pair_meet (hl : 5 ≤ l) (hm : 5 ≤ m) (hw : 0 ≤ a.w) (g : Loads) :
    Meet (pairOutput c r P Q g) := by
  rw [pairOutput_apply]
  have n := arm_origin c r Q P hm hw g.swap
  simp only [swap_center] at n
  filter_upwards [arm_origin c r P Q hl hw g,n,
    ae_restrict_of_ae (c.boundary (centerLoads P Q g))] with t hp hq h
  constructor
  · exact (hp 0).trans (h.value.trans (hq 0).symm)
  · exact (hp 1).trans (h.slope.trans (congrArg Neg.neg (hq 1).symm))
  · exact (hp 2).trans (h.second.trans (hq 2).symm)
  · exact (hp 3).trans (h.third.trans (congrArg Neg.neg (hq 3).symm))

theorem pair_regular (h : Matching.Front a) (hl : 5 ≤ l) (hm : 5 ≤ m)
    (hw : 0 ≤ a.w) (g : Loads) : Paired l m a.w η (pairOutput c r P Q g) :=
  ⟨arm_regular c r P Q h hl hw g,arm_regular c r Q P h hm hw g.swap,
   pair_meet c r P Q hl hm hw g⟩

theorem pair_estimate {B : ℝ} (hb : ∀ t, ‖c.U t‖ ≤ B)
    (hl : 1 ≤ l) (hm : 1 ≤ m) (hw : 0 ≤ a.w) (g : Loads) :
    PairBound (pairOutput c r P Q g) (armBound c r B * ‖g‖) := by
  have e := arm_estimate c r Q P hb hm hw g.swap
  rw [swapLoads_norm] at e
  exact ⟨arm_estimate c r P Q hb hl hw g,e⟩

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.pair_meet
#print axioms LengthGrowth.TwoEnds.pair_regular
#print axioms LengthGrowth.TwoEnds.pair_estimate
