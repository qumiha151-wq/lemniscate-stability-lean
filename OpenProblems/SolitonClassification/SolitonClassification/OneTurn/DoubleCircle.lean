import SolitonClassification.OneTurn.Rigidity
import SolitonClassification.Third.Theorem

/-! # The only remaining sector for the third level -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open ClosedSimilarity.Turning
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.OneTurn


open Minimum Physical Paired

/-- Strict sign of the physical bending-product dissipation for every
noncircular nonzero-turn slice in the closed sublevel. No symmetry. -/
theorem strict_loss (C : ClosedUnitFrenetCurve)
    (nonzero : (∫ s in (0:ℝ)..C.period,C.positionCurvature s) ≠ 0)
    (cap : C.period*(∫ s in (0:ℝ)..C.period,C.positionCurvature s^2) ≤ 16*π^2)
    (noncircle : ∃ s t,C.positionCurvature s ≠ C.positionCurvature t) :
    (∫ s in (0:ℝ)..C.period,C.positionCurvature s^2)*
        (∫ s in (0:ℝ)..C.period,C.positionCurvature s*C.positionForce s) <
      2*C.period*(∫ s in (0:ℝ)..C.period,C.positionForce s^2) := by
  by_contra! fail
  have w : loss C ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (pow_nonneg C.period_pos.le _) (sub_nonpos.mpr fail)
  rw [C.positionCurvature_eq] at noncircle
  obtain ⟨s,t,e⟩ := noncircle
  rcases rigid C cap w with h|⟨K,_,_,_,j,_⟩|⟨K,_,_,_,j,_⟩
  · exact nonzero h
  · exact e ((j s).trans (j t).symm)
  exact e ((j s).trans (j t).symm)

/-- Nonzero turning in this sublevel forces a once- or twice-traversed
circle, including the endpoint and arbitrary rotational coefficient. -/
theorem nonzero_turn (C : ClosedUnitFrenetCurve) {α b u v : ℝ}
    (law : ∀ s,C.positionForce s =
      -α*C.normalSupport s-b*C.tangentSupport s+u*C.ty s-v*C.tx s)
    (nonzero : (∫ s in (0:ℝ)..C.period,C.positionCurvature s) ≠ 0)
    (cap : C.period*bending C ≤ 16*π^2) :
    (C.period*bending C=4*π^2 ∧ Round C) ∨ (C.period*bending C=16*π^2 ∧ Double C) := by
  rcases (rigid C cap (Physical.identity (show Similarity C α b u v from law)).le).resolve_left
    nonzero with h|h
  · exact Or.inl ⟨h.energy,h⟩
  exact Or.inr ⟨h.energy,h⟩

open ShapeMoments ShapeMoments.Shooting Families Preparation Third

theorem only_zero_turn {C : ClosedUnitFrenetCurve} (self : Images.SelfSimilar C)
    (lower : 36*π < bendingAction C) (upper : bendingAction C < 16*π^2) :
    (∫ s in (0:ℝ)..C.period,C.positionCurvature s) = 0 := by
  have ab : bendingAction C=C.period*bending C := by
    rw [bendingAction,bending,C.positionCurvature_eq]
  obtain ⟨α,b,u,v,h⟩ := (Images.three_criteria C).2.2.mpr self
  rw [ab] at lower upper
  by_contra z
  rcases nonzero_turn C (α:=α) (b:=b) (u:=u) (v:=v) h z upper.le with e|e
  · exact (separation.trans lower).ne e.1.symm
  exact upper.ne e.1

/-- Either the double circle attains the third level, or the third level
is lower and *every* profile there has zero turning and is primitive.
No assertion of uniqueness in the zero-turn sector is made here. -/
theorem third_level_reduction :
    ∃ c : ℝ,36*π<c ∧ IsLeast (attained ∩ Ioi (36*π)) c ∧
      (c=16*π^2 ∨ (c<16*π^2 ∧ (∃ p,prime p ∧ action p=c) ∧
        (∀ p,Canonical p → action p=c → prime p) ∧
        ∀ C,Images.SelfSimilar C → bendingAction C=c →
          (∫ s in (0:ℝ)..C.period,C.positionCurvature s)=0)) := by
  obtain ⟨c,a,b,h⟩ := third_alternative
  refine ⟨c,a,b,?_⟩
  rcases h with e|⟨w,i,j⟩
  · exact Or.inl e
  refine Or.inr ⟨w,i,j,?_⟩
  intro C self t
  exact only_zero_turn self (a.trans_eq t.symm) (t.trans_lt w)

/-- An exact criterion for the uncomputed value of the third level. -/
theorem double_criterion :
    IsLeast (attained ∩ Ioi (36*π)) (16*π^2) ↔
      ∀ C,Images.SelfSimilar C → (∫ s in (0:ℝ)..C.period,C.positionCurvature s)=0 →
        36*π < bendingAction C → 16*π^2 ≤ bendingAction C := by
  constructor
  · exact fun h C p _ lo => h.2 ⟨⟨C,p,rfl⟩,lo⟩
  intro h
  refine ⟨⟨double_attained,double_bound⟩,?_⟩
  rintro x ⟨⟨C,p,rfl⟩,lo⟩
  exact le_of_not_gt fun hi => hi.not_ge (h C p (only_zero_turn p lo hi) lo)

end ClosedSimilarity.OneTurn

#print axioms ClosedSimilarity.OneTurn.strict_loss
#print axioms ClosedSimilarity.OneTurn.nonzero_turn
#print axioms ClosedSimilarity.OneTurn.only_zero_turn
#print axioms ClosedSimilarity.OneTurn.third_level_reduction
#print axioms ClosedSimilarity.OneTurn.double_criterion
