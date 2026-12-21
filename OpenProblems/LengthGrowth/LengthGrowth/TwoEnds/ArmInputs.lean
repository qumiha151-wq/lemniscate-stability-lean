import LengthGrowth.TwoEnds.SideWindows

/-! # Feed the same even load and opposite odd loads into the central solve -/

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

abbrev Loads := Forcing × Forcing

def halfDifference : Loads →L[ℝ] Forcing :=
  (2:ℝ)⁻¹ • (ContinuousLinearMap.fst ℝ Forcing Forcing - ContinuousLinearMap.snd ℝ _ _)

def halfTotal : Loads →L[ℝ] Forcing :=
  (2:ℝ)⁻¹ • (ContinuousLinearMap.fst ℝ Forcing Forcing + ContinuousLinearMap.snd ℝ _ _)

theorem loads_add (g : Loads) : halfTotal g + halfDifference g = g.1 := by
  change (2:ℝ)⁻¹ • (g.1 + g.2) + (2:ℝ)⁻¹ • (g.1 - g.2) = g.1
  rw [← smul_add,show g.1+g.2+(g.1-g.2) = (2:ℝ) • g.1 by rw [two_smul]; abel]
  exact inv_smul_smul₀ (by norm_num) _

theorem swapped_inputs (g : Loads) :
    halfTotal g.swap = halfTotal g ∧ halfDifference g.swap = -halfDifference g := by
  change (2:ℝ)⁻¹ • (g.2+g.1) = (2:ℝ)⁻¹ • (g.1+g.2) ∧
    (2:ℝ)⁻¹ • (g.2-g.1) = -((2:ℝ)⁻¹ • (g.1-g.2))
  rw [add_comm,← smul_neg,neg_sub]
  exact ⟨rfl,rfl⟩

def onFree : (D × E) →L[ℂ] Free :=
  (domain.subtypeL.coprod evenDomain.subtypeL).codRestrict freeDomain
    (fun p => compat_add p.1.property.1 p.2.property.1)

theorem onFree_val (o : D) (e : E) : (onFree (o,e)).val = o.val+e.val := rfl

theorem onFree_op (M : ArmModel a) (h : CenterPair a J K) (o : D) (e : E) :
    M.onArm (onFree (o,e)) = (farL a.w + J) o + (farEven a.w + K) e := by
  change M.op (o.val+e.val) = _
  rw [map_add,M.odd_op h.odd,M.even_op h.even]

theorem onFree_boundary (o : D) (e : E) :
    Transmits (onFree (o,e)).val (onFree (-o,e)).val := by
  change Transmits (o.val+e.val) (-o.val+e.val)
  rw [add_comm,add_comm (-o.val),← sub_eq_add_neg]
  exact sector_matching e o

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.loads_add
#print axioms LengthGrowth.TwoEnds.swapped_inputs
#print axioms LengthGrowth.TwoEnds.onFree_op
#print axioms LengthGrowth.TwoEnds.onFree_boundary
